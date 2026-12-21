module

public import WStar.HilbertPresheafCategory
public import WStar.HomNorm

/-!
# Normal Hilbert presheaves with uniformly bounded transformations

The indexing W*-category may lack infinite sums, so a morphism must
specify a uniform bound on its components. The objects are exactly the
normal linear dagger presheaves used for complete indexing categories.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [∀ X Y : B, Norm (X ⟶ Y)] (preduals : Presentation B)

/-- The bounded-transformation version of the normal presheaf category. -/
structure BoundedPresheaf where
  val : Presheaf.{v} preduals

namespace BoundedPresheaf

variable {preduals}

/-- The uniform bound is a property of an ordinary natural transformation. -/
def bounded (F targetPresheaf : BoundedPresheaf.{v} preduals) : Submodule ℂ (F.val.obj ⟶ targetPresheaf.val.obj) where
  carrier := {f | ∃ M : ℝ, 0 ≤ M ∧ ∀ X, ‖f.app X‖ ≤ M}
  zero_mem' := ⟨0, le_rfl, fun X => by rw [NatTrans.app_zero, CStarCategory.norm_zero]⟩
  add_mem' := by
    rintro f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
    refine ⟨M + N, add_nonneg hM hN, fun X => ?_⟩
    rw [NatTrans.app_add]
    exact (CStarCategory.norm_add_le _ _).trans (add_le_add (hf X) (hg X))
  smul_mem' := by
    rintro c f ⟨M, hM, hf⟩
    refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun X => ?_⟩
    rw [NatTrans.app_smul, CStarCategory.norm_smul]
    exact mul_le_mul_of_nonneg_left (hf X) (norm_nonneg _)

instance : Category (BoundedPresheaf.{v} preduals) where
  Hom F targetPresheaf := ↥(bounded F targetPresheaf)
  id F := ⟨𝟙 F.val.obj, 1, zero_le_one, fun X => CStarCategory.norm_id_le_one _⟩
  comp f g := ⟨f.val ≫ g.val, by
    obtain ⟨M, hM, hf⟩ := f.property
    obtain ⟨N, hN, hg⟩ := g.property
    exact ⟨M * N, mul_nonneg hM hN, fun X =>
      (CStarCategory.norm_comp_le (f.val.app X) (g.val.app X)).trans
        (mul_le_mul (hf X) (hg X) (CStarCategory.norm_nonneg _) hM)⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g k := Subtype.ext (Category.assoc f.val g.val k.val)

variable {F targetPresheaf : BoundedPresheaf.{v} preduals}

theorem hom_ext {f g : F ⟶ targetPresheaf} (h : ∀ X, f.val.app X = g.val.app X) : f = g :=
  Subtype.ext (NatTrans.ext (funext h))

instance : Preadditive (BoundedPresheaf.{v} preduals) where
  homGroup F targetPresheaf := inferInstanceAs (AddCommGroup (bounded F targetPresheaf))
  add_comp _ _ _ f g k := Subtype.ext (Preadditive.add_comp _ _ _ f.val g.val k.val)
  comp_add _ _ _ f g k := Subtype.ext (Preadditive.comp_add _ _ _ f.val g.val k.val)

instance : Linear ℂ (BoundedPresheaf.{v} preduals) where
  homModule F targetPresheaf := inferInstanceAs (Module ℂ (bounded F targetPresheaf))
  smul_comp _ _ _ c f g := Subtype.ext (Linear.smul_comp _ _ _ c f.val g.val)
  comp_smul _ _ _ f c g := Subtype.ext (Linear.comp_smul _ _ _ f.val c g.val)

instance : DaggerCategory (BoundedPresheaf.{v} preduals) where
  dagger f := ⟨f.val.dagger, by
    obtain ⟨M, hM, hf⟩ := f.property
    refine ⟨M,hM,fun X => ?_⟩
    rw [NatTrans.dagger_app, CStarCategory.norm_dagger]
    exact hf X⟩
  dagger_id F := Subtype.ext (NatTrans.dagger_id F.val.obj)
  dagger_comp f g := Subtype.ext (NatTrans.dagger_comp f.val g.val)
  dagger_dagger f := Subtype.ext (NatTrans.dagger_dagger f.val)

instance : DaggerPreadditive (BoundedPresheaf.{v} preduals) where
  dagger_add f g := by
    apply hom_ext
    intro X
    change (f.val + g.val).dagger.app X = (f.val.dagger + g.val.dagger).app X
    rw [NatTrans.dagger_app, NatTrans.app_add, NatTrans.app_add,
      NatTrans.dagger_app, NatTrans.dagger_app, dagger_add]

instance : DaggerLinear ℂ (BoundedPresheaf.{v} preduals) where
  dagger_smul c f := by
    apply hom_ext
    intro X
    change (c • f.val).dagger.app X = (star c • f.val.dagger).app X
    rw [NatTrans.dagger_app, NatTrans.app_smul, NatTrans.app_smul,
      NatTrans.dagger_app, dagger_smul]

/-- The pointwise Hilbert space functor. -/
def evaluate (preduals : Presentation B) (X : B) : BoundedPresheaf.{v} preduals ⥤ HilbertCat.{0,v} ℂ where
  obj F := F.val.obj.obj (Opposite.op X)
  map f := f.val.app (Opposite.op X)

instance (X : B) : (evaluate.{v} preduals X).Additive where
  map_add := by intros; rfl

instance (X : B) : (evaluate.{v} preduals X).Linear ℂ where
  map_smul := by intros; rfl

instance (X : B) : (evaluate.{v} preduals X).PreservesDagger where
  map_dagger f := NatTrans.dagger_app f.val (Opposite.op X)

instance (F targetPresheaf : BoundedPresheaf.{v} preduals) : Norm (F ⟶ targetPresheaf) where
  norm f := sSup (Set.range (fun X : B => ‖(evaluate preduals X).map f‖))

end BoundedPresheaf
end WStar.Hilbert
