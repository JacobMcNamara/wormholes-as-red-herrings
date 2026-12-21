module

public import WStar.HilbertPresentation
public import WStar.ExtensionComparison

/-!
# Extending unitary group actions across W*-completion
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Extension

universe w h

variable {A C : Type*} [Category* A] [Category* C]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C]
  [DaggerCategory A] [DaggerCategory C]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ HilbertCat.{0,h} ℂ} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals : Presentation C}
  (E : Extension preduals Hilbert.presentation I F) (gen : Generates.{w} I)
  {G : Type*} [Group G] (ρ : ∀ X : A, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))

set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 60000

/-- The action at a group element as a unitary natural transformation. -/
def actionIso (k : G) : F ≅ F :=
  NatIso.ofComponents (fun X => (HilbertCat.isUnitary_linearIsometryEquiv
    (X := F.obj X) (Y := F.obj X) (ρ X k)).toIso) (by
    intro X Y f
    simp only [IsUnitary.toIso_hom]
    exact ContinuousLinearMap.ext fun x => (nat f k x).symm)

omit [Preadditive A] [Linear ℂ A] [DaggerCategory A] [DaggerPreadditive A]
  [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A] [F.Additive]
  [F.Linear ℂ] [F.PreservesDagger] in
theorem actionIso_app (k : G) (X : A) :
    (actionIso ρ nat k).hom.app X = (ρ X k : F.obj X →L[ℂ] F.obj X) := by
  simp only [actionIso, NatIso.ofComponents_hom_app, IsUnitary.toIso_hom]

/-- Acting on the comparison, leaving the underlying functor unchanged. -/
def translate (k : G) : Extension preduals Hilbert.presentation I F where
  functor := E.functor
  normal := E.normal
  restriction := actionIso ρ nat k ≪≫ E.restriction
  unitary X := by
    change IsUnitary ((actionIso ρ nat k).hom.app X ≫ E.restriction.hom.app X)
    rw [actionIso_app]
    exact (HilbertCat.isUnitary_linearIsometryEquiv
      (X := F.obj X) (Y := F.obj X) (ρ X k)).comp (E.unitary X)

def liftedIso (k : G) : E.functor ≅ E.functor :=
  E.comparison (E.translate ρ nat k) gen

theorem liftedIso_unitary (k : G) (X : C) :
    IsUnitary ((E.liftedIso gen ρ nat k).hom.app X) :=
  E.comparison_unitary (E.translate ρ nat k) gen X

theorem liftedIso_app (k : G) (X : A) :
    E.restriction.hom.app X ≫ (E.liftedIso gen ρ nat k).hom.app (I.obj X) =
      (actionIso ρ nat k).hom.app X ≫ E.restriction.hom.app X :=
  E.comparison_restriction (E.translate ρ nat k) gen X

theorem liftedIso_one : (E.liftedIso gen ρ nat 1).hom = 𝟙 E.functor := by
  apply gen.nat_ext E.normal
  intro X
  apply (cancel_epi (E.restriction.hom.app X)).mp
  erw [E.liftedIso_app, NatTrans.id_app, Category.comp_id]
  have h : (actionIso ρ nat 1).hom.app X = 𝟙 (F.obj X) := by
    apply ContinuousLinearMap.ext
    intro x
    change (actionIso ρ nat 1).hom.app X x = _
    rw [actionIso_app]
    change ρ X 1 x = x
    rw [map_one]
    rfl
  rw [h, Category.id_comp]

theorem liftedIso_mul (k l : G) :
    (E.liftedIso gen ρ nat (k * l)).hom =
      (E.liftedIso gen ρ nat l).hom ≫ (E.liftedIso gen ρ nat k).hom := by
  apply gen.nat_ext E.normal
  intro X
  apply (cancel_epi (E.restriction.hom.app X)).mp
  rw [E.liftedIso_app, NatTrans.comp_app, ← Category.assoc, E.liftedIso_app,
    Category.assoc, E.liftedIso_app, ← Category.assoc]
  congr 1
  rw [actionIso_app, actionIso_app, actionIso_app]
  apply ContinuousLinearMap.ext
  intro x
  change ρ X (k * l) x = ρ X k (ρ X l x)
  rw [map_mul]
  rfl

/-- The representation on any completed object. -/
def liftedAction (X : C) : G →* (E.functor.obj X ≃ₗᵢ[ℂ] E.functor.obj X) where
  toFun k := HilbertCat.linearIsometryEquivOfUnitary _ (E.liftedIso_unitary gen ρ nat k X)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [HilbertCat.linearIsometryEquivOfUnitary_apply]
    rw [E.liftedIso_one gen ρ nat]
    rfl
  map_mul' k l := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [HilbertCat.linearIsometryEquivOfUnitary_apply,
      show ∀ a b : E.functor.obj X ≃ₗᵢ[ℂ] E.functor.obj X, (a * b) x = a (b x)
        from fun _ _ => rfl, HilbertCat.linearIsometryEquivOfUnitary_apply,
      HilbertCat.linearIsometryEquivOfUnitary_apply]
    rw [E.liftedIso_mul]
    rfl

theorem liftedAction_natural {X Y : C} (f : X ⟶ Y) (k : G) (x : E.functor.obj X) :
    E.functor.map f (E.liftedAction gen ρ nat X k x) =
      E.liftedAction gen ρ nat Y k (E.functor.map f x) :=
  by
    simp only [liftedAction, MonoidHom.coe_mk, OneHom.coe_mk,
      HilbertCat.linearIsometryEquivOfUnitary_apply]
    exact congrArg (fun u : E.functor.obj X ⟶ E.functor.obj Y => u x)
      ((E.liftedIso gen ρ nat k).hom.naturality f).symm

def restrictionUnitary (X : A) : F.obj X ≃ₗᵢ[ℂ] E.functor.obj (I.obj X) :=
  HilbertCat.linearIsometryEquivOfUnitary _ (E.unitary X)

theorem restriction_intertwines (X : A) (k : G) (x : F.obj X) :
    E.liftedAction gen ρ nat (I.obj X) k (E.restrictionUnitary X x) =
      E.restrictionUnitary X (ρ X k x) :=
  by
    have e := E.liftedIso_app gen ρ nat k X
    rw [actionIso_app] at e
    simp only [liftedAction, MonoidHom.coe_mk, OneHom.coe_mk, restrictionUnitary,
      HilbertCat.linearIsometryEquivOfUnitary_apply]
    exact congrArg (fun u : F.obj X ⟶ E.functor.obj (I.obj X) => u x) e

end WStar.Extension
