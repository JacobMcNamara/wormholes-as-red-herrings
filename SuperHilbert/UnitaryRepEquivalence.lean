module

public import SuperHilbert.UnitaryRep
public import SuperHilbert.Grading
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalence with a category of unitary representations

A faithful functor to Hilbert spaces with a natural strongly continuous
action gives an equivalence if it realizes all bounded intertwiners and
every representation is unitarily realized. A specified central element
of order dividing two induces the grading on this category.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace SuperHilbert.UnitaryRep

universe h

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : UnitaryRep.{h} G}

section Unitaries

variable (e : X.space ≃ₗᵢ[ℂ] Y.space) (he : ∀ k x, e (X.ρ k x) = Y.ρ k (e x))

theorem unitary_intertwiner :
    IsUnitary (X := X) (Y := Y) (⟨(e : X.space →L[ℂ] Y.space), he⟩ : X ⟶ Y) := by
  have h := HilbertCat.isUnitary_linearIsometryEquiv (X := X.space) (Y := Y.space) e
  rw [isUnitary_iff]
  exact ⟨Subtype.ext h.hom_dagger_id, Subtype.ext h.dagger_hom_id⟩

def isoOfUnitary : X ≅ Y where
  hom := ⟨(e : X.space →L[ℂ] Y.space), he⟩
  inv := dagger (X := X) (Y := Y) ⟨(e : X.space →L[ℂ] Y.space), he⟩
  hom_inv_id := (unitary_intertwiner e he).hom_dagger_id
  inv_hom_id := (unitary_intertwiner e he).dagger_hom_id

theorem isoOfUnitary_inv : (isoOfUnitary e he).inv = dagger (isoOfUnitary e he).hom := rfl

@[simp] theorem isoOfUnitary_hom_val :
    (isoOfUnitary e he).hom.val = (e : X.space →L[ℂ] Y.space) := rfl

end Unitaries

section Equivalence

variable {C : Type*} [Category* C] (F : C ⥤ HilbertCat.{0,h} ℂ)
  (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
  (cont : ∀ X x, Continuous (fun g => ρ X g x))
  (full : ∀ X Y : C, ∀ T : F.obj X →L[ℂ] F.obj Y,
    (∀ g x, T (ρ X g x) = ρ Y g (T x)) → ∃ f : X ⟶ Y, F.map f = T)
  (ess : ∀ (W : Type h) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (σ : G →* (W ≃ₗᵢ[ℂ] W)), (∀ x, Continuous (fun g => σ g x)) →
      ∃ X : C, ∃ e : F.obj X ≃ₗᵢ[ℂ] W, ∀ g x, e (ρ X g x) = σ g (e x))

include full in
theorem induced_full : (induced F ρ nat cont).Full where
  map_surjective {X Y} T := by
    obtain ⟨f,hf⟩ := full X Y T.val T.property
    exact ⟨f,Subtype.ext hf⟩

include ess in
theorem induced_unitary_preimage (Y : UnitaryRep.{h} G) :
    ∃ X : C, ∃ e : (induced F ρ nat cont).obj X ≅ Y, e.inv = dagger e.hom := by
  obtain ⟨X,e,he⟩ := ess Y.space Y.ρ Y.continuous
  exact ⟨X, isoOfUnitary (X := (induced F ρ nat cont).obj X) (Y := Y) e he, rfl⟩

include full ess in
theorem induced_isEquivalence [F.Faithful] : (induced F ρ nat cont).IsEquivalence where
  full := induced_full F ρ nat cont full
  essSurj := ⟨fun Y => by
    obtain ⟨X,e,_⟩ := induced_unitary_preimage F ρ nat cont ess Y
    exact ⟨X, ⟨e⟩⟩⟩

end Equivalence

section Parity

variable (z : G) (hz : z * z = 1) (hc : ∀ g, z * g = g * z)

/-- The grading from an element of order dividing two, allowing the
trivial grading when the element acts trivially. -/
def grading (X : UnitaryRep.{h} G) (z : G) (hz : z * z = 1) : Grading X.space where
  parity := X.ρ z
  involutive x := by
    change (X.ρ z * X.ρ z) x = x
    rw [← map_mul, hz, map_one]
    rfl

theorem intertwiner_even (f : X ⟶ Y) (x : X.space) :
    f.val ((X.grading z hz).parity x) = (Y.grading z hz).parity (f.val x) :=
  f.property z x

theorem map_homogeneous (f : X ⟶ Y) {p : Bool} {x : X.space}
    (hx : (X.grading z hz).Homogeneous p x) :
    (Y.grading z hz).Homogeneous p (f.val x) := by
  rw [Grading.Homogeneous, ← intertwiner_even z hz, hx]
  cases p <;> simp

include hc in
theorem action_even (X : UnitaryRep.{h} G) (g : G) (x : X.space) :
    (X.grading z hz).parity (X.ρ g x) = X.ρ g ((X.grading z hz).parity x) := by
  change (X.ρ z * X.ρ g) x = (X.ρ g * X.ρ z) x
  rw [← map_mul, hc, map_mul]

/-- Central parity acts by a unitary natural automorphism of the identity. -/
def parityIso : 𝟭 (UnitaryRep.{h} G) ≅ 𝟭 (UnitaryRep.{h} G) :=
  NatIso.ofComponents
    (fun X => isoOfUnitary (X := X) (Y := X) (X.grading z hz).parity
      (action_even z hz hc X))
    (fun f => Subtype.ext (ContinuousLinearMap.ext fun x => (intertwiner_even z hz f x).symm))

theorem parityIso_square (X : UnitaryRep.{h} G) :
    (parityIso z hz hc).hom.app X ≫ (parityIso z hz hc).hom.app X = 𝟙 X :=
  Subtype.ext (ContinuousLinearMap.ext (X.grading z hz).involutive)

theorem parityIso_unitary (X : UnitaryRep.{h} G) :
    (parityIso z hz hc).inv.app X = dagger ((parityIso z hz hc).hom.app X) := rfl

end Parity
end SuperHilbert.UnitaryRep
