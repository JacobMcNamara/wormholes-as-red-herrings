module

public import WStar.HilbertPresheafNorm
public import WStar.NormalFaithful
public import WStar.LiftedPresentation

/-!
# The W*-presentation of a represented Hilbert presheaf category

Transport hom preduals through the unitary inverse, using the uniform
operator norm. The resulting normality is intrinsic. A linear dagger
functor into this category is normal exactly when every evaluation is
normal.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Representation

open scoped Presheaf

universe u w v

variable {C : Type u} [Category.{w} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)] {preduals₁ : Presentation C} {P : Pairing.{max v w} C}
  (A : Representation preduals₁ P) (d : P.DetectsNorm)

/-- Hom preduals in the uniform operator norm. -/
def presheafPresentation : Presentation (Presheaf.{max v w} preduals₁) :=
  Presentation.inducedLarge.{max u v} preduals₁ A.equivalence.inverse (A.norm_inverse d)

theorem normal_inverse : (A.presheafPresentation d).Normal preduals₁ A.equivalence.inverse :=
  Presentation.normal_inducedLarge.{max u v} preduals₁ A.equivalence.inverse (A.norm_inverse d)

include d in
theorem norm_forward {X Y : C} (f : X ⟶ Y) : ‖A.equivalence.functor.map f‖ = ‖f‖ :=
  (d f).csSup_eq ⟨_,X,rfl⟩

theorem normal_evaluate (X : C) :
    (A.presheafPresentation d).Normal presentation (Presheaf.evaluate preduals₁ X) :=
  ((A.test_normal X).comp (A.normal_inverse d)).of_iso
    (isoWhiskerRight A.equivalence.counitIso (Presheaf.evaluate preduals₁ X))

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C]

include A d in
theorem category : let := A.cStar d; WStarCategory (Presheaf.{max v w} preduals₁) := by
  let := A.cStar d
  exact (A.presheafPresentation d).category

theorem normal_forward : preduals₁.Normal (A.presheafPresentation d) A.equivalence.functor := by
  let := A.cStar d
  let : A.equivalence.symm.functor.Additive := inferInstanceAs A.equivalence.inverse.Additive
  let : A.equivalence.symm.functor.Linear ℂ := inferInstanceAs (A.equivalence.inverse.Linear ℂ)
  let : A.equivalence.symm.inverse.PreservesDagger :=
    inferInstanceAs A.equivalence.functor.PreservesDagger
  exact Presentation.Normal.inverse A.equivalence.symm (A.normal_inverse d)

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [∀ X Y : B, Norm (X ⟶ Y)] [DaggerPreadditive B] [DaggerLinear ℂ B] [CStarCategory B]
  (preduals₂ : Presentation B) (H : B ⥤ Presheaf.{max v w} preduals₁)
  [H.Additive] [H.Linear ℂ] [H.PreservesDagger]

/-- The transported preduals detect normality pointwise. -/
theorem normal_iff_evaluate :
    preduals₂.Normal (A.presheafPresentation d) H ↔
      ∀ X, preduals₂.Normal presentation (H ⋙ Presheaf.evaluate preduals₁ X) := by
  constructor
  · exact fun n X => (A.normal_evaluate d X).comp n
  · let := A.cStar d
    intro n Y Z
    refine (preduals₂.hom Y Z).normal_of_family ((A.presheafPresentation d).hom (H.obj Y) (H.obj Z))
      (fun X : C => presentation.hom _ _) (H.mapLinearMap ℂ) (M := 1)
      (fun f => by rw [one_mul]; exact H.norm_map_le f)
      (fun X => (Presheaf.evaluate preduals₁ X).mapLinearMap ℂ)
      (fun X => A.normal_evaluate d X _ _) ?_ (fun X => n X Y Z)
    intro f hf
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    exact funext fun X => hf X.unop

end WStar.Hilbert.Representation
