module

public import Wormholes.BUBlockDecomposition

/-!
# Unitary comparisons of objects detected by the sectors

An isometry of Hilbert spaces for each multiplicity gives a unitary
comparison of the objects. The lifts of any specified family are unique.
In particular this detects equivalence of objects using simple test
objects alone.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

theorem sectorMap_unitary (e : X ≅ Y) (he : e.inv = dagger e.hom) (i : sectors.Index) :
    (sectorMap sectors cylinders i e.hom).adjoint.comp (sectorMap sectors cylinders i e.hom) =
      ContinuousLinearMap.id ℂ _ ∧
    (sectorMap sectors cylinders i e.hom).comp (sectorMap sectors cylinders i e.hom).adjoint =
      ContinuousLinearMap.id ℂ _ := by
  rw [← sectorMap_dagger, ← he, ← sectorMap_comp, ← sectorMap_comp,
    Iso.hom_inv_id, Iso.inv_hom_id, sectorMap_id, sectorMap_id]
  exact ⟨rfl, rfl⟩

def blockUnitary (e : X ≅ Y) (he : e.inv = dagger e.hom) (i : sectors.Index) :
    sectorHilbert sectors cylinders i X ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i Y where
  toFun := sectorMap sectors cylinders i e.hom
  invFun := sectorMap sectors cylinders i e.inv
  left_inv x := by
    rw [he, sectorMap_dagger]
    exact DFunLike.congr_fun (sectorMap_unitary sectors cylinders e he i).1 x
  right_inv x := by
    rw [he, sectorMap_dagger]
    exact DFunLike.congr_fun (sectorMap_unitary sectors cylinders e he i).2 x
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := DFunLike.congr_fun (sectorMap_unitary sectors cylinders e he i).1 x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    change ‖sectorMap sectors cylinders i e.hom x‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg (sectorMap sectors cylinders i e.hom x)), ← Real.sqrt_sq (norm_nonneg x),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, h]

theorem exists_unique_unitary_of_blocks
    (U : ∀ i, sectorHilbert sectors cylinders i X ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i Y) :
    ∃! e : X ≅ Y, e.inv = dagger e.hom ∧
      ∀ i, sectorMap sectors cylinders i e.hom = (U i : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert
        sectors cylinders i Y) := by
  let T (i : sectors.Index) : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y :=
    U i
  have hn (i) : ‖T i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (U i).norm_map x |>.trans (one_mul _).symm |>.le
  obtain ⟨f,hf,hu⟩ := exists_unique_of_blocks sectors cylinders T zero_le_one hn
  have h₁ : f ≫ dagger f = 𝟙 X := by
    apply sectorMap_ext sectors cylinders
    intro i
    rw [sectorMap_comp, sectorMap_dagger, hf, sectorMap_id]
    unfold T
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    exact ContinuousLinearMap.ext ((U i).symm_apply_apply)
  have h₂ : dagger f ≫ f = 𝟙 Y := by
    apply sectorMap_ext sectors cylinders
    intro i
    rw [sectorMap_comp, sectorMap_dagger, hf, sectorMap_id]
    unfold T
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    exact ContinuousLinearMap.ext ((U i).apply_symm_apply)
  exact ⟨⟨f,dagger f,h₁,h₂⟩,⟨rfl,hf⟩,fun e he => Iso.ext (hu e.hom he.2)⟩

theorem unitary_iff_multiplicities (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (∃ e : X ≅ Y, e.inv = dagger e.hom) ↔
      ∀ i, Nonempty (sectorHilbert sectors cylinders i X ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i Y) := by
  constructor
  · rintro ⟨e,he⟩ i
    exact ⟨blockUnitary sectors cylinders e he i⟩
  · intro h
    obtain ⟨e,he,_⟩ := exists_unique_unitary_of_blocks sectors cylinders (X := X) (Y := Y)
      (fun i => Classical.choice (h i))
    exact ⟨e,he.1⟩

end Wormholes.TracePairingData.CBU
