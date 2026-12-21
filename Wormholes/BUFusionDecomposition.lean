module

public import Wormholes.BUFusionTotal
public import Wormholes.OrthogonalHilbertDistribute
public import Wormholes.HilbertObjectTriples

/-!
# The multiplicity of a product in the baby universe category

For any output label ρ and any completed objects X and Y the multiplicity
of ρ in X ⊗ Y is a Hilbert sum indexed by the two input sectors.
The identifying unitary is defined on elementary tensors by composition,
independently of any fiber functor.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 60000

attribute [local irreducible] tensor tensorMap

variable (X Y : CBU.{w} bordisms partitionFunction traceFolds) (k : sectors.Index)

abbrev fusionSummand :=
  HilbertObject.triple
    (fun a : sectors.Index × sectors.Index => multiplicity (sector_simple sectors cylinders a.1) X)
    (fun a => multiplicity (sector_simple sectors cylinders a.2) Y)
    (fun a => multiplicity (sector_simple sectors cylinders k) (sector.{w} sectors a.1 ⊠ sector sectors a.2))

abbrev fusionSum := lp (fusionSummand symmetricLaws sectors X Y k) 2

def fusionDecomposition : fusionSum symmetricLaws sectors X Y k ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders k
    (X ⊠ Y) :=
  HilbertObject.orthogonalTriples
    (fun a : sectors.Index × sectors.Index => multiplicity (sector_simple sectors cylinders a.1) X)
    (fun a => multiplicity (sector_simple sectors cylinders a.2) Y)
    (fun a => multiplicity (sector_simple sectors cylinders k) (sector.{w} sectors a.1 ⊠ sector sectors a.2))
    (multiplicity (sector_simple sectors cylinders k) (X ⊠ Y))
    (fun _ x y z => fuse symmetricLaws sectors x y z)
    (fun _ x u y v z w => fuse_inner symmetricLaws sectors x u y v z w)
    (fun a b h x y z u v w => fuse_orthogonal symmetricLaws sectors
      (i := a.1) (j := a.2) (i' := b.1) (j' := b.2) h x y z u v w)
    (fuse_dense symmetricLaws sectors X Y k)

theorem fusionDecomposition_pure (i j : sectors.Index)
    (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders j Y)
      (z : fusionSpace.{w} symmetricLaws sectors i j k) :
    fusionDecomposition symmetricLaws sectors X Y k
        (lp.single 2 (i,j) (HilbertObject.triplePure x y z)) =
      fuse symmetricLaws sectors x y z := by
  refine Eq.trans (congrArg (fusionDecomposition symmetricLaws sectors X Y k) ?_)
    (HilbertObject.orthogonalTriples_pure
    (fun a : sectors.Index × sectors.Index => multiplicity (sector_simple sectors cylinders a.1) X)
    (fun a => multiplicity (sector_simple sectors cylinders a.2) Y)
    (fun a => multiplicity (sector_simple sectors cylinders k) (sector.{w} sectors a.1 ⊠ sector sectors a.2))
    (multiplicity (sector_simple sectors cylinders k) (X ⊠ Y))
    (fun _ x y z => fuse symmetricLaws sectors x y z)
    (fun _ x u y v z w => fuse_inner symmetricLaws sectors x u y v z w)
    (fun a b h x y z u v w => fuse_orthogonal symmetricLaws sectors
      (i := a.1) (j := a.2) (i' := b.1) (j' := b.2) h x y z u v w)
    (fuse_dense symmetricLaws sectors X Y k) (i,j) x y z)
  exact single_independent

theorem fuse_natural {X' Y' : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ X') (g : Y ⟶ Y')
    (i j : sectors.Index) (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders j Y)
    (z : fusionSpace.{w} symmetricLaws sectors i j k) :
    sectorMap sectors cylinders k (f ⊠ₘ g) (fuse symmetricLaws sectors x y z) =
      fuse symmetricLaws sectors (sectorMap sectors cylinders i f x) (sectorMap sectors cylinders j g y) z := by
  change (z ≫ (x ⊠ₘ y)) ≫ (f ⊠ₘ g) = z ≫ ((x ≫ f) ⊠ₘ (y ≫ g))
  erw [Category.assoc, tensorMap_comp]

end Wormholes.TracePairingData.CBU
