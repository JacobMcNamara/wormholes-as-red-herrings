module

public import Wormholes.BUFusionGram
public import Wormholes.BUBordismFusion
public import Wormholes.BUSectorClassification
public import Wormholes.BUImageTensor
public import Wormholes.MultiplicityRank

/-!
# Finite, graded fusion rules

The dimension of a fusion Hilbert space equals the number of
occurrences of the output in a finite resolution of the product.
The formula on completed multiplicity spaces agrees with the projection
calculation made before the construction of a fiber functor.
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

local notation "ketBoundaryIsos" => symmetricLaws.ketBoundaryIsos.partialComposition
local notation "obj[" i "," j "]" => sectors.fusionObject cylinders ketBoundaryIsos symmetricLaws.tensorGlue i j

set_option maxHeartbeats 340000

attribute [local irreducible] tensor

def multiplicityImageEquiv (k : sectors.Index) (T : ProjectorImage bordisms partitionFunction traceFolds) :
    sectorHilbert sectors cylinders k (ofProjector.{w} T) ≃ₗ[ℂ] (sectors.rep k ⟶ T) where
  toFun x := imageCompress (X := sectors.rep k) (Y := T) x
  invFun y := imageMap y
  left_inv x := imageMap_compress (X := sectors.rep k) (Y := T) x
  right_inv y := imageCompress_map y
  map_add' x y := (imageHomEquiv.{w} (sectors.rep k) T).symm.map_add x y
  map_smul' c x := (imageHomEquiv.{w} (sectors.rep k) T).symm.map_smul c x

def sectorTensor (i j : sectors.Index) :
    tensor ketBoundaryIsos cylinders symmetricLaws.tensorGlue (sector.{w} sectors i)
      (sector sectors j) ≅ ofProjector obj[i,j] :=
  imageTensor symmetricLaws (sectors.rep i) (sectors.rep j)

theorem sectorTensor_unitary (i j : sectors.Index) :
    (sectorTensor.{w} symmetricLaws sectors i j).inv = dagger (sectorTensor symmetricLaws sectors i j).hom :=
  imageTensor_unitary symmetricLaws (sectors.rep i) (sectors.rep j)

def fusionImageEquiv (i j k : sectors.Index) :
    fusionSpace.{w} symmetricLaws sectors i j k ≃ₗ[ℂ] (sectors.rep k ⟶ obj[i,j]) :=
  (blockUnitary sectors cylinders (sectorTensor symmetricLaws sectors i j)
    (sectorTensor_unitary symmetricLaws sectors i j) k).toLinearEquiv.trans
    (multiplicityImageEquiv.{w} (cylinders := cylinders) sectors k obj[i,j])

theorem fusionSpace_finite (i j k : sectors.Index) :
    FiniteDimensional ℂ (fusionSpace.{w} symmetricLaws sectors i j k) := by
  let T := sectors.fusion cylinders ketBoundaryIsos symmetricLaws.tensorGlue i j
  let e := (fusionImageEquiv.{w} symmetricLaws sectors i j k).trans (T.decomposition.sectorEquiv cylinders k)
  exact e.symm.finiteDimensional

/-- The fusion coefficient is independent of the chosen resolution. -/
theorem fusionSpace_finrank (i j k : sectors.Index) (resolution : sectors.Resolution obj[i,j]) :
    Module.finrank ℂ (fusionSpace.{w} symmetricLaws sectors i j k) = resolution.multiplicity k :=
  (fusionImageEquiv.{w} symmetricLaws sectors i j k).finrank_eq.trans (resolution.finrank_hom cylinders k)

theorem fusionSpace_finite_support (i j : sectors.Index) :
    Set.Finite {k | 0 < Module.finrank ℂ (fusionSpace.{w} symmetricLaws sectors i j k)} := by
  let T := sectors.fusion cylinders ketBoundaryIsos symmetricLaws.tensorGlue i j
  apply T.support.finite_toSet.subset
  intro k hk
  exact (T.mem_support_iff k).mpr (by rwa [← fusionSpace_finrank.{w} symmetricLaws sectors i j k T])

/-- The fusion space 𝒱_{μν}^ρ vanishes unless [ρ] = [μ] + [ν]. -/
theorem fusionSpace_zero_of_degree (i j k : sectors.Index)
    (h : boundaryOps.bordismClass (sectors.rep k).obj ≠
      boundaryOps.bordismClass (sectors.rep i).obj + boundaryOps.bordismClass (sectors.rep j).obj)
    (z : fusionSpace.{w} symmetricLaws sectors i j k) : z = 0 := by
  have hn (l : sectors.Index) :
      (sector.{w} sectors l).HasBordismDegree boundaryOps (boundaryOps.bordismClass (sectors.rep l).obj) :=
    fun _ _ => rfl
  exact (hn k).orthogonal ((hn i).tensor symmetricLaws (hn j)) h z

end Wormholes.TracePairingData.CBU
