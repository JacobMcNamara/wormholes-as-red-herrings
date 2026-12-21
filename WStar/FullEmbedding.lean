module

public import WStar.HomNorm
public import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# C*-categories under fully faithful linear dagger embeddings
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.HomNorm

namespace WStar

variable {A C : Type*} [Category* A] [Preadditive A] [Linear ℂ A]
  [Category* C] [Preadditive C] [Linear ℂ C]
  (i : A ⥤ C) [i.Full] [i.Faithful] [i.Additive] [i.Linear ℂ]

/-- The inverse on hom spaces, using the given functor's preimage. -/
def preimageLinear (X Y : A) : (i.obj X ⟶ i.obj Y) →ₗ[ℂ] (X ⟶ Y) where
  toFun := i.preimage
  map_add' f g := by
    apply i.map_injective
    rw [i.map_preimage, i.map_add, i.map_preimage, i.map_preimage]
  map_smul' c f := by
    apply i.map_injective
    rw [i.map_preimage, RingHom.id_apply, i.map_smul, i.map_preimage]

variable [DaggerCategory A] [DaggerCategory C] [i.PreservesDagger]

omit [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [i.Additive] [i.Linear ℂ] in
theorem preimage_dagger {X Y : A} (f : i.obj X ⟶ i.obj Y) :
    i.preimage (dagger f) = dagger (i.preimage f) := by
  apply i.map_injective
  rw [i.map_preimage, i.map_dagger, i.map_preimage]

variable [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  (hi : ∀ {X Y : A} (f : X ⟶ Y), ‖i.map f‖ = ‖f‖)

include hi in
omit [DaggerCategory A] [DaggerPreadditive A] [DaggerLinear ℂ A] [i.PreservesDagger] [i.Full] in
private theorem homCore (X Y : A) : NormedSpace.Core ℂ (X ⟶ Y) where
  norm_nonneg f := (hi f).symm ▸ CStarCategory.norm_nonneg (i.map f)
  norm_smul c f := by rw [← hi, i.map_smul, CStarCategory.norm_smul, hi]
  norm_triangle f g := by
    rw [← hi, i.map_add, ← hi f, ← hi g]
    exact CStarCategory.norm_add_le _ _
  norm_eq_zero_iff f := by
    rw [← hi, CStarCategory.norm_eq_zero, ← i.map_zero, i.map_injective.eq_iff]

include hi in
/-- A fully faithful, isometric, complex linear dagger embedding
into a C*-category supplies a C*-category on the existing norms. -/
theorem cStarCategory_of_embedding : CStarCategory A where
  normedSpaceCore := homCore i hi
  completeSpace X Y := by
    let := NormedAddCommGroup.ofCore (homCore i hi X Y)
    let := NormedSpace.ofCore (homCore i hi X Y)
    let e : (X ⟶ Y) ≃ₗᵢ[ℂ] (i.obj X ⟶ i.obj Y) :=
      ⟨LinearEquiv.ofBijective (i.mapLinearMap ℂ) ⟨i.map_injective, i.map_surjective⟩, hi⟩
    exact e.toIsometryEquiv.completeSpace
  norm_comp_le f g := by
    rw [← hi, i.map_comp, ← hi f, ← hi g]
    exact CStarCategory.norm_comp_le _ _
  norm_mul_self_le f := by
    rw [← hi f, ← hi (f ≫ dagger f), i.map_comp, i.map_dagger]
    exact CStarCategory.norm_mul_self_le _
  exists_self_comp_dagger_eq f := by
    obtain ⟨g, hg⟩ := CStarCategory.exists_self_comp_dagger_eq (i.map f)
    refine ⟨i.preimage g, i.map_injective ?_⟩
    rw [i.map_comp, i.map_comp, i.map_dagger, i.map_dagger, i.map_preimage, hg]

end WStar
