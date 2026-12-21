module

public import Wormholes.DualInvolution
public import Wormholes.MultiplicityRank

/-!
# Frobenius reciprocity for the fusion multiplicities

The channel spaces in the actual resolutions are related by a linear
equivalence. Multiplicities can be greater than one. The unit occurs
exactly once for a dual pair, and never for other pairs.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (i j k : sectors.Index)

def fusionRotation :
    (sectors.rep k ⟶ symmetricLaws.pairObj sectors i j) ≃ₗ[ℂ] (symmetricLaws.pairObj sectors k
      (symmetricLaws.dualSectorIndex sectors j) ⟶ sectors.rep i) :=
  (symmetricLaws.dualizeRightOutputEquiv (repHSProjector cylinders sectors k)
    (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors j)).trans
    (ProjectorImage.homRebase (symmetricLaws.pairDualIso sectors k j) (Iso.refl _))

theorem fusion_reciprocity :
    (symmetricLaws.resolution sectors i j).multiplicity k =
      (symmetricLaws.resolution sectors k (symmetricLaws.dualSectorIndex sectors j)).multiplicity i := by
  rw [← (symmetricLaws.resolution sectors i j).finrank_hom cylinders k,
    ← (symmetricLaws.resolution sectors k (symmetricLaws.dualSectorIndex sectors j)).finrank_hom_rev cylinders i]
  exact (symmetricLaws.fusionRotation sectors i j k).finrank_eq

theorem fusion_swap :
    (symmetricLaws.resolution sectors i j).multiplicity k = (symmetricLaws.resolution sectors j i).multiplicity
      k := by
  rw [← (symmetricLaws.resolution sectors i j).finrank_hom cylinders k, ← (symmetricLaws.resolution sectors
    j i).finrank_hom cylinders k]
  exact (ProjectorImage.homRebase (Iso.refl (sectors.rep k)) (symmetricLaws.swapSector sectors i j)).finrank_eq

theorem fusion_reciprocity_left :
    (symmetricLaws.resolution sectors i j).multiplicity k =
      (symmetricLaws.resolution sectors (symmetricLaws.dualSectorIndex sectors i) k).multiplicity j := by
  rw [symmetricLaws.fusion_swap sectors i j, symmetricLaws.fusion_reciprocity sectors j i,
    symmetricLaws.fusion_swap sectors k]

def scalarEquiv (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) :
    (sectors.rep i ⟶ sectors.rep i) ≃ₗ[ℂ] ℂ where
  toFun := sectors.scalar cylinders
  invFun c := c • 𝟙 (sectors.rep i)
  left_inv f := (sectors.scalar_same cylinders f).symm
  right_inv c := sectors.scalar_eq cylinders _ c rfl
  map_add' := sectors.scalar_add cylinders
  map_smul' := sectors.scalar_smul cylinders

variable (unitorLaws : boundaryOps.UnitorLaws)
include unitorLaws

theorem fusion_unitMultiplicity :
    (symmetricLaws.resolution sectors i j).multiplicity (sectors.unitIndex spatial) =
      if symmetricLaws.dualSectorIndex sectors j = i then 1 else 0 := by
  let e := (ProjectorImage.homRebase (sectors.unitIso spatial).symm
    (Iso.refl (symmetricLaws.pairObj sectors i j))).trans (symmetricLaws.homFromUnitEquiv sectors unitorLaws i j)
  rw [← (symmetricLaws.resolution sectors i j).finrank_hom cylinders (sectors.unitIndex spatial)]
  refine e.finrank_eq.trans ?_
  split
  · rename_i h
    rw [h, (scalarEquiv cylinders sectors i).finrank_eq, Module.finrank_self]
  · rename_i h
    have : Subsingleton (sectors.rep (symmetricLaws.dualSectorIndex sectors j) ⟶ sectors.rep i) :=
      ⟨fun a b => (sectors.separate _ _ h a).trans (sectors.separate _ _ h b).symm⟩
    exact Module.finrank_zero_of_subsingleton

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
