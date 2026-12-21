module

public import WStar.HilbertFullness
public import WStar.Completion
public import SuperHilbert.IntertwinerEmbedding
public import SuperHilbert.OrthogonalIntertwiners

/-!
# Realization of unitary representations by W*-completion

Let a W*-Cauchy complete category act faithfully and normally on
Hilbert spaces, with a unitary symmetry of this action. If fullness
onto intertwiners holds on generators, every representation densely
spanned by the images of intertwiners from the generators occurs
up to unitary equivalence. No countability assumption is needed.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

universe w h

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  {F : C ⥤ HilbertCat.{0,h} ℂ} [F.PreservesDagger] [F.Faithful]
  {G : Type*} [Group G] {W : Type h} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [CompleteSpace W]

/-- A full action on endomorphisms realizes any subrepresentation
by splitting the projection onto it. -/
theorem Hilbert.realize_subrepresentation
    (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
    (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
    (Y : C) (full : ∀ T : F.obj Y →L[ℂ] F.obj Y,
      (∀ k x, T (ρ Y k x) = ρ Y k (T x)) → ∃ f : Y ⟶ Y, F.map f = T)
    (c : IsCauchyComplete.{w} C) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (E : W →ₗᵢ[ℂ] F.obj Y) (hE : ∀ k x, E (σ k x) = ρ Y k (E x)) :
    ∃ X : C, ∃ U : (F.obj X) ≃ₗᵢ[ℂ] W, ∀ k x, U (ρ X k x) = σ k (U x) := by
  let e : HilbertCat.of ℂ W ⟶ F.obj Y := E.toContinuousLinearMap
  have he : e ≫ dagger e = 𝟙 _ := E.adjoint_comp_self
  have hadj := SuperHilbert.adjoint_intertwines E.toContinuousLinearMap
    (ρ := σ) (σ := ρ Y) hE
  obtain ⟨p, hp⟩ := full (dagger e ≫ e) (fun k x =>
    (congrArg E (hadj k x)).trans (hE k _))
  have hi : p ≫ p = p := by
    apply F.map_injective
    rw [F.map_comp, hp, Category.assoc, ← Category.assoc e, he, Category.id_comp]
  have hs : dagger p = p := by
    apply F.map_injective
    rw [F.map_dagger, hp, dagger_comp, dagger_dagger]
  obtain ⟨X, r, hr, hrp⟩ := c.splits p hi hs
  have hr' : F.map r ≫ dagger (F.map r) = 𝟙 _ := by
    rw [← F.map_dagger, ← F.map_comp, hr, F.map_id]
  have hrp' : dagger (F.map r) ≫ F.map r = dagger e ≫ e := by
    rw [← F.map_dagger, ← F.map_comp, hrp, hp]
  have hu : IsUnitary (F.map r ≫ dagger e) := by
    rw [isUnitary_iff, dagger_comp, dagger_dagger]
    constructor
    · rw [Category.assoc, ← Category.assoc (dagger e), ← hrp',
        ← Category.assoc, ← Category.assoc, hr', Category.id_comp, hr']
    · rw [Category.assoc, ← Category.assoc (dagger (F.map r)), hrp',
        ← Category.assoc, ← Category.assoc, he, Category.id_comp, he]
  refine ⟨X, HilbertCat.linearIsometryEquivOfUnitary _ hu, fun k x => ?_⟩
  rw [HilbertCat.linearIsometryEquivOfUnitary_apply, HilbertCat.linearIsometryEquivOfUnitary_apply]
  exact (congrArg (fun y => ContinuousLinearMap.adjoint E.toContinuousLinearMap y)
    (nat r k x)).trans (hadj k _)

variable {A : Type*} [Category* A] [Linear ℂ C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {preduals : Presentation C} {I : A ⥤ C} [F.Additive] [F.Linear ℂ]

/-- Fullness on generators and a total family of intertwiners into
`W` imply that `W` is unitarily equivalent to an object of the
completed category. -/
theorem Generates.realize_intertwiners (g : Generates.{w} I)
    (n : preduals.Normal Hilbert.presentation F) (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
    (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
    (full : ∀ X Y : A, ∀ T : F.obj (I.obj X) →L[ℂ] F.obj (I.obj Y),
      (∀ k x, T (ρ (I.obj X) k x) = ρ (I.obj Y) k (T x)) →
        ∃ f : I.obj X ⟶ I.obj Y, F.map f = T)
    (c : IsCauchyComplete.{h} C) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (dense : Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : F.obj (I.obj i) →L[ℂ] W,
      (∀ k y, T (ρ (I.obj i) k y) = σ k (T y)) ∧ ∃ y, T y = x} : Set W)) :
    ∃ X : C, ∃ U : (F.obj X) ≃ₗᵢ[ℂ] W, ∀ k x, U (ρ X k x) = σ k (U x) := by
  obtain ⟨J, a, T, hT, ho, hd⟩ := SuperHilbert.orthogonal_intertwiners
    (V := fun i => (F.obj (I.obj i) : Type h)) (fun i => ρ (I.obj i)) σ dense
  obtain ⟨Y, u, hu⟩ := c.sums J (fun j => I.obj (a j))
  have hs := hu.map n
  have hi (j) (x y : F.obj (I.obj (a j))) :
      inner ℂ (F.map (u j) x) (F.map (u j) y) = inner ℂ x y := by
    rw [← HilbertCat.inner_dagger_left]
    exact congrArg (fun f : F.obj (I.obj (a j)) ⟶ F.obj (I.obj (a j)) => inner ℂ (f x) y)
      (hs.isometry j)
  have hp {j k} (h : j ≠ k) (x : F.obj (I.obj (a j))) (y : F.obj (I.obj (a k))) :
      inner ℂ (F.map (u j) x) (F.map (u k) y) = 0 := by
    rw [← HilbertCat.inner_dagger_left]
    have e := congrArg (fun f : F.obj (I.obj (a j)) ⟶ F.obj (I.obj (a k)) => inner ℂ (f x) y)
      (hs.orthogonal h)
    exact e.trans (inner_zero_left _)
  obtain ⟨E, hE⟩ := SuperHilbert.intertwiner_embedding
    (V := fun j => (F.obj (I.obj (a j)) : Type h)) (fun j => ρ (I.obj (a j)))
    σ (ρ Y) T hT ho hd (fun j => F.map (u j)) (fun j => nat (u j)) hi hp
  exact Hilbert.realize_subrepresentation ρ nat Y (g.full_intertwiners n ρ nat full Y Y) c σ E hE

end WStar
