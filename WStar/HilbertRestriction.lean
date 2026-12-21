module

public import WStar.HilbertRepresentation
public import WStar.HilbertCompletion
public import WStar.OppositeCStar
public import WStar.OppositeGeneration
public import WStar.CauchyExtension

/-!
# Restricting a Yoneda presentation to generators

Extend a normal presheaf from the generators to the completed category,
then represent the extension. The comparison is unitary at every object
of the original category. The representing arrow is determined by these
tests alone.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Representation

universe v

variable {B C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [DaggerPreadditive B] [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  {preduals₁ : Presentation C} {P : Pairing.{v} C} (A : Representation preduals₁ P)
  {I : B ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  (g : Generates.{v} I) {preduals₂ : Presentation B}
  (n : ∀ X Y, (preduals₁.hom (I.obj X) (I.obj Y)).Normal (preduals₂.hom X Y) I.preimage)

include A g n in
theorem representableOn (F : Bᵒᵖ ⥤ HilbertCat.{0,v} ℂ)
    [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
    (hF : preduals₂.opposite.Normal presentation F) :
    ∃ Y, ∃ e : I.op ⋙ P.against Y ≅ F, e.inv = e.hom.dagger := by
  have h := Presentation.normalOn_of_preimage hF (Presentation.normal_preimage_op n)
  obtain ⟨E⟩ := CauchyLift.exists_extension h g.op isCauchyComplete
  let K : Presheaf.{v} preduals₁ :=
    ⟨E.functor, E.additive, E.linear, E.dagger, E.normal⟩
  let e := isoWhiskerLeft I.op (A.comparison K) ≪≫ E.restriction.symm
  refine ⟨A.obj K, e, e.inv_eq_dagger_iff.mpr (fun X => ?_)⟩
  have he := (A.comparison K).inv_eq_dagger_iff.mp (A.unitary K) (I.op.obj X)
  have hr := (E.restriction.app X).isUnitary_hom_iff.mp (E.unitary X)
  have hu : IsUnitary (E.restriction.inv.app X) := by
    change dagger (E.restriction.hom.app X) = E.restriction.inv.app X at hr
    rw [← hr]
    exact (E.unitary X).dagger
  exact he.comp hu

include A g in
omit [Preadditive B] [Linear ℂ B] [DaggerCategory B] [DaggerPreadditive B]
  [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger] in
theorem restricted_injective {Y Z : C} :
    Function.Injective (fun f : Y ⟶ Z => whiskerLeft I.op (P.transform f)) := by
  intro f k h
  apply A.fullyFaithful.map_injective
  exact Generates.nat_ext (A.against_normal Y) g.op
    (fun X => congrArg (fun τ => τ.app X) h)

end WStar.Hilbert.Representation
