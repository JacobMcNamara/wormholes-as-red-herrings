module

public import Wormholes.BUFusionBoundary
public import Wormholes.HilbertObjectDistribute

/-!
# The three-boundary decomposition of §8.3

In ℋ_{(B ⊔ C) ⊔ Ā}, the summand at (ρ, μ, ν) is the Hilbert tensor
product of the multiplicity spaces of μ on B and ν on C, the fusion
space Hom(ρ, μ ⊗ ν), and the multiplicity space of ρ̄ on Ā. We compute
the unitary on elementary tensors by fusion and composition.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (A B C : Obj)

attribute [local irreducible] preparedTensor fusionPost boundaryFusion
  twoSidedDecomposition sectorDaggerConjugate

abbrev boundarySummand :=
  fusionSummand symmetricLaws sectors (prepared.{w} partitionFunction traceFolds B)
    (prepared partitionFunction traceFolds C)

abbrev threeBoundarySum :=
  (HilbertObject.tensorPairSum (boundarySummand.{w} symmetricLaws sectors B C)
    (fun k => HomFromConjugateSector.{w} symmetricLaws sectors k A)).space

/-- Put the elementary pair in the single summand (ρ, μ, ν). -/
def threeBoundarySingle (k : sectors.Index) (a : sectors.Index × sectors.Index)
    (x : boundarySummand.{w} symmetricLaws sectors B C k a) (y : HomFromConjugateSector.{w} symmetricLaws
      sectors k A) :
    threeBoundarySum.{w} symmetricLaws sectors A B C :=
  HilbertObject.singlePair (boundarySummand.{w} symmetricLaws sectors B C) (fun l =>
    HomFromConjugateSector.{w} symmetricLaws sectors l A)
    k a x y

def regroupBoundaryFusion :
    threeBoundarySum.{w} symmetricLaws sectors A B C ≃ₗᵢ[ℂ] barOverlapSum.{w} symmetricLaws sectors A
      (disjointUnion.obj B C) :=
  HilbertObject.distribute (boundarySummand.{w} symmetricLaws sectors B C) (fun k =>
    HomFromConjugateSector.{w} symmetricLaws sectors k A)
    (targetSpaces := fun k => HomFromSector.{w} sectors cylinders k (disjointUnion.obj B C))
      (boundaryFusion.{w} symmetricLaws sectors B C)

theorem regroupBoundaryFusion_single (k : sectors.Index) (a : sectors.Index × sectors.Index)
    (x : boundarySummand.{w} symmetricLaws sectors B C k a) (y : HomFromConjugateSector.{w} symmetricLaws
      sectors k A) :
    regroupBoundaryFusion symmetricLaws sectors A B C (threeBoundarySingle symmetricLaws sectors A B C k a x y) =
      lp.single 2 k (HilbertTensor.pure (boundaryFusion symmetricLaws sectors B C k (lp.single 2 a x)) y) :=
  HilbertObject.distribute_single (boundarySummand.{w} symmetricLaws sectors B C) (fun l =>
    HomFromConjugateSector.{w} symmetricLaws sectors l A)
    (targetSpaces := fun l => HomFromSector.{w} sectors cylinders l (disjointUnion.obj B C))
      (boundaryFusion.{w} symmetricLaws sectors B C) k a x y

attribute [local irreducible] regroupBoundaryFusion

def threeBoundaryDecomposition :
    threeBoundarySum.{w} symmetricLaws sectors A B C ≃ₗᵢ[ℂ]
      (partitionFunction.kernel (disjointUnion.obj (disjointUnion.obj B C) (kets.bar A))).Hilbert :=
  (regroupBoundaryFusion.{w} symmetricLaws sectors A B C).trans (twoSidedDecomposition symmetricLaws unitorLaws
    sectors A (disjointUnion.obj B C))

theorem threeBoundaryDecomposition_single (k : sectors.Index) (a : sectors.Index × sectors.Index)
    (x : boundarySummand.{w} symmetricLaws sectors B C k a) (y : HomFromConjugateSector.{w} symmetricLaws
      sectors k A) :
    threeBoundaryDecomposition symmetricLaws unitorLaws sectors A B C (threeBoundarySingle symmetricLaws
      sectors A B C k a x y) =
      universalKetUnitary kets partitionFunction A (disjointUnion.obj B C)
        (pairHalfERBridges sectors cylinders A (disjointUnion.obj B C) k (boundaryFusion.{w} symmetricLaws
          sectors B C k (lp.single 2 a x))
          ((sectorDaggerConjugate symmetricLaws unitorLaws sectors k A).symm y)) := by
  rw [threeBoundaryDecomposition, LinearIsometryEquiv.trans_apply,
    regroupBoundaryFusion_single, twoSidedDecomposition_pure]

attribute [local irreducible] threeBoundaryDecomposition

theorem threeBoundaryDecomposition_pure (k i j : sectors.Index)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomFromSector.{w} sectors cylinders j C)
    (z : fusionSpace.{w} symmetricLaws sectors i j k) (t : HomFromConjugateSector.{w} symmetricLaws sectors
      k A) :
    threeBoundaryDecomposition symmetricLaws unitorLaws sectors A B C
      (threeBoundarySingle symmetricLaws sectors A B C k (i,j) (HilbertObject.triplePure x y z) t) =
      universalKetUnitary kets partitionFunction A (disjointUnion.obj B C)
        (pairHalfERBridges sectors cylinders A (disjointUnion.obj B C) k
          (fusionPost symmetricLaws sectors B C k (fuse symmetricLaws sectors x y z))
          ((sectorDaggerConjugate symmetricLaws unitorLaws sectors k A).symm t)) := by
  rw [← boundaryFusion_pure symmetricLaws sectors B C k i j x y z]
  exact threeBoundaryDecomposition_single symmetricLaws unitorLaws sectors A B C k (i,j)
    (HilbertObject.triplePure x y z) t

end Wormholes.TracePairingData.CBU
