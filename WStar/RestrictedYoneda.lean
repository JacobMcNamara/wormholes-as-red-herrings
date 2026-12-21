module

public import WStar.BoundedExtension
public import WStar.BoundedPresheaf
public import WStar.HilbertRestriction

/-!
# The Yoneda functor tested on a generating full subcategory

Natural transformations of the restricted presheaves are required to
have a uniform bound. Every such transformation extends along the
generating resolutions and is represented by a unique arrow.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Representation

universe v

variable {B C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [∀ X Y : B, Norm (X ⟶ Y)]
  {preduals₁ : Presentation C} {P : Pairing.{v} C} (A : Representation preduals₁ P)
  {I : B ⥤ C} [I.Full] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {preduals₂ : Presentation B} (n : preduals₂.Normal preduals₁ I) (g : Generates.{v} I)

/-- Only components on the original labels are retained. -/
def restricted : C ⥤ BoundedPresheaf.{v} preduals₂ where
  obj Y := ⟨⟨I.op ⋙ P.against Y, inferInstance, inferInstance, inferInstance,
    (A.against_normal Y).comp n.op⟩⟩
  map f := ⟨whiskerLeft I.op (P.transform f), ‖f‖, CStarCategory.norm_nonneg _,
    fun X => (P.test (I.obj X.unop)).norm_map_le f⟩
  map_id Y := BoundedPresheaf.hom_ext (fun X => P.post_id (I.obj X.unop) Y)
  map_comp f h := BoundedPresheaf.hom_ext (fun X => P.post_comp (I.obj X.unop) f h)

instance : (A.restricted n).Additive where
  map_add {_ _} {f h} := BoundedPresheaf.hom_ext (fun X => P.post_add (I.obj X.unop) f h)

instance : (A.restricted n).Linear ℂ where
  map_smul f c := BoundedPresheaf.hom_ext (fun X => P.post_smul (I.obj X.unop) c f)

instance : (A.restricted n).PreservesDagger where
  map_dagger f := by
    apply BoundedPresheaf.hom_ext
    intro X
    change (P.test (I.obj X.unop)).map (dagger f) =
      (whiskerLeft I.op (P.transform f)).dagger.app X
    rw [NatTrans.dagger_app]
    exact (P.test (I.obj X.unop)).map_dagger f

include g in
theorem restricted_surjective {X Y : C} (f : (A.restricted n).obj X ⟶ (A.restricted n).obj Y) :
    ∃ k : X ⟶ Y, (A.restricted n).map k = f := by
  obtain ⟨M,hM,hf⟩ := f.property
  obtain ⟨τ,⟨_,ht⟩,_⟩ := g.op.extend_bounded (A.against_normal X) (A.against_normal Y)
    f.val hM hf
  refine ⟨A.fullyFaithful.preimage τ, BoundedPresheaf.hom_ext (fun U => ?_)⟩
  exact (congrArg (fun t => t.app (I.op.obj U)) (A.fullyFaithful.map_preimage τ)).trans (ht U)

/-- Full faithfulness on uniformly bounded transformations. -/
def restrictedFull : (A.restricted n).FullyFaithful where
  preimage f := (A.restricted_surjective n g f).choose
  map_preimage f := (A.restricted_surjective n g f).choose_spec
  preimage_map f := A.restricted_injective g (congrArg Subtype.val
    (A.restricted_surjective n g ((A.restricted n).map f)).choose_spec)

end WStar.Hilbert.Representation
