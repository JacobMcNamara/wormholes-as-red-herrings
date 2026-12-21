module

public import WStar.RestrictedNorm
public import WStar.LiftedPresentation
public import WStar.NormalFaithful
public import WStar.CauchyEquivalence

/-!
# The W*-category of bounded transformations on generators

Lift the hom preduals along the isometric inverse. Both directions of
the restricted Yoneda equivalence are normal. Evaluation at any original
object is normal and these evaluations jointly detect normal functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Representation

universe u s w v

variable {B : Type u} {C : Type*} [Category.{w} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category.{s} B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [DaggerPreadditive B] [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  {preduals₁ : Presentation C} {P : Pairing.{max v w} C} (A : Representation preduals₁ P)
  {I : B ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {preduals₂ : Presentation B} (n : preduals₂.Normal preduals₁ I) (g : Generates.{max v w} I)

variable (d : P.DetectsNorm)

local notation "L" => A.restrictedEquivalence n g

/-- The preduals inducing pointwise normality. -/
def restrictedPresentation : Presentation (BoundedPresheaf.{max v w} preduals₂) :=
  Presentation.inducedLarge.{max u v} preduals₁ (L).inverse (A.restricted_norm_inverse n g d)

local notation "V" => A.restrictedPresentation n g d

theorem restricted_normal_inverse : (V).Normal preduals₁ (L).inverse :=
  Presentation.normal_inducedLarge.{max u v} preduals₁ (L).inverse (A.restricted_norm_inverse n g d)

theorem restricted_normal_forward : preduals₁.Normal (V) (L).functor := by
  let := A.restricted_cStar n g d
  let : (L).symm.functor.Additive := inferInstanceAs (L).inverse.Additive
  let : (L).symm.functor.Linear ℂ := inferInstanceAs ((L).inverse.Linear ℂ)
  let : (L).symm.inverse.PreservesDagger := inferInstanceAs (L).functor.PreservesDagger
  exact Presentation.Normal.inverse (L).symm (A.restricted_normal_inverse n g d)

theorem restricted_normal_evaluate (X : B) :
    (V).Normal presentation (BoundedPresheaf.evaluate preduals₂ X) :=
  ((A.test_normal (I.obj X)).comp (A.restricted_normal_inverse n g d)).of_iso
    (isoWhiskerRight (L).counitIso (BoundedPresheaf.evaluate preduals₂ X))

include A n g d in
theorem restricted_category :
    let := A.restricted_cStar n g d; WStarCategory (BoundedPresheaf.{max v w} preduals₂) := by
  let := A.restricted_cStar n g d
  exact (V).category

universe t

include A n g in
theorem restricted_complete (h : IsCauchyComplete.{t} C) :
    IsCauchyComplete.{t} (BoundedPresheaf.{max v w} preduals₂) :=
  h.of_unitary_equivalence (L) (A.restricted_counit_unitary n g)

variable {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  [∀ X Y : E, Norm (X ⟶ Y)] [DaggerPreadditive E] [DaggerLinear ℂ E] [CStarCategory E]
  (preduals₃ : Presentation E) (H : E ⥤ BoundedPresheaf.{max v w} preduals₂)
  [H.Additive] [H.Linear ℂ] [H.PreservesDagger]

attribute [local irreducible] restrictedPresentation

theorem restricted_normal_iff_evaluate :
    preduals₃.Normal (V) H ↔ ∀ X, preduals₃.Normal presentation (H ⋙ BoundedPresheaf.evaluate preduals₂ X) := by
  constructor
  · exact fun h X => (A.restricted_normal_evaluate n g d X).comp h
  · let := A.restricted_cStar n g d
    intro h Y Z
    refine (preduals₃.hom Y Z).normal_of_family ((V).hom (H.obj Y) (H.obj Z))
      (fun X : B => presentation.hom ((BoundedPresheaf.evaluate preduals₂ X).obj (H.obj Y))
        ((BoundedPresheaf.evaluate preduals₂ X).obj (H.obj Z))) (H.mapLinearMap ℂ) (M := 1)
      (fun f => by rw [one_mul]; exact H.norm_map_le f)
      (fun X => (BoundedPresheaf.evaluate preduals₂ X).mapLinearMap ℂ)
      (fun X => A.restricted_normal_evaluate n g d X _ _) ?_ (fun X => h X Y Z)
    intro f hf
    exact BoundedPresheaf.hom_ext fun X => hf X.unop

end WStar.Hilbert.Representation
