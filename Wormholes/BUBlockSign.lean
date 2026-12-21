module

public import Wormholes.BUBlockDecomposition

/-!
# Signs on the sector multiplicity spaces

A choice of signs gives a uniformly bounded family of scalar operators,
including on zero multiplicity spaces. The operator decomposition lifts
it to a self-adjoint involution natural on the whole category.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 39000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)
  (s : sectors.Index → ℂ) (hs : ∀ i, s i ^ 2 = 1)

include hs in
theorem exists_blockSign (X : CBU.{w} bordisms partitionFunction traceFolds) :
    ∃ f : X ⟶ X, ∀ i, sectorMap sectors cylinders i f = s i • ContinuousLinearMap.id ℂ _ := by
  refine (exists_unique_of_blocks sectors cylinders (X := X) (Y := X)
    (fun i => s i • ContinuousLinearMap.id ℂ (sectorHilbert sectors cylinders i X)) zero_le_one ?_).exists
  intro i
  have hn : ‖s i‖ = 1 := by rcases sq_eq_one_iff.mp (hs i) with h | h <;> simp [h]
  rw [norm_smul, hn, one_mul]
  exact ContinuousLinearMap.norm_id_le

/-- The operator acting by the indicated scalar on each sector. -/
def blockSign (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶ X :=
  (exists_blockSign sectors cylinders s hs X).choose

@[simp] theorem sectorMap_blockSign (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    sectorMap sectors cylinders i (blockSign sectors cylinders s hs X) = s i • ContinuousLinearMap.id ℂ _ :=
  (exists_blockSign sectors cylinders s hs X).choose_spec i

theorem blockSign_apply (i : sectors.Index) (f : sector sectors i ⟶ X) :
    f ≫ blockSign sectors cylinders s hs X = s i • f :=
  DFunLike.congr_fun (sectorMap_blockSign sectors cylinders s hs i X) f

theorem blockSign_natural (f : X ⟶ Y) :
    f ≫ blockSign sectors cylinders s hs Y = blockSign sectors cylinders s hs X ≫ f := by
  refine sectorMap_ext sectors cylinders fun i => ?_
  rw [sectorMap_comp, sectorMap_comp, sectorMap_blockSign, sectorMap_blockSign]
  exact ContinuousLinearMap.ext fun x => (map_smul (sectorMap sectors cylinders i f) (s i) x).symm

theorem blockSign_square (X : CBU.{w} bordisms partitionFunction traceFolds) :
    blockSign sectors cylinders s hs X ≫ blockSign sectors cylinders s hs X = 𝟙 X := by
  refine sectorMap_ext sectors cylinders fun i => ?_
  rw [sectorMap_comp, sectorMap_blockSign, sectorMap_id]
  refine ContinuousLinearMap.ext fun x => ?_
  change s i • s i • x = x
  rw [smul_smul, ← sq, hs i, one_smul]

theorem blockSign_self (X : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (blockSign sectors cylinders s hs X) = blockSign sectors cylinders s hs X := by
  refine sectorMap_ext sectors cylinders fun i => ?_
  rw [sectorMap_dagger, sectorMap_blockSign]
  rcases sq_eq_one_iff.mp (hs i) with h | h <;>
    simp only [h, neg_smul, one_smul, map_neg, ContinuousLinearMap.adjoint_id]

end Wormholes.TracePairingData.CBU
