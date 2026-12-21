module

public import Wormholes.ProductFactor
public import Wormholes.SectorProductDensity
public import Wormholes.RowGeneration
public import Wormholes.DirectSumInsertion

/-!
# Passing from products of simple objects to arbitrary boundary objects
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

/-- Any closed subspace containing the generators for every tensor product of
two simple arrows already contains the generators for the entire product boundary. -/
theorem basisTensor_mem_of_rows (A B : Obj) (V : Submodule ℂ (sectors.extendedHilbert cylinders
    (disjointUnion.obj A B)))
    (hc : IsClosed (V : Set (sectors.extendedHilbert cylinders (disjointUnion.obj A B))))
    (h : ∀ (i j : sectors.Index) (a : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A)
      (b : sectors.rep j ⟶ identityProjector partitionFunction traceFolds B) r,
        symmetricLaws.fusionSummandVector sectors a b r ∈ V)
    (z : FiberIndex cylinders sectors m) (f : sectors.rep m ⟶ identityProjector partitionFunction traceFolds
      (disjointUnion.obj A B)) :
    sectors.basisTensor cylinders z f ∈ V := by
  let J := sectors.basisTensorMap cylinders (disjointUnion.obj A B) z
  let preimage := V.comap J.toLinearMap
  have hD : IsClosed (preimage : Set (bordisms.HSHom partitionFunction (sectors.rep m).obj
    (disjointUnion.obj A B))) := hc.preimage J.continuous
  let x := f.val (sectors.rep m).obj (repHSProjector cylinders sectors m).ket
  suffices x ∈ preimage by
    change sectors.basisTensorMap cylinders (disjointUnion.obj A B) z (f.val (sectors.rep m).obj
      (repHSProjector cylinders sectors m).ket) ∈ V at this
    erw [sectors.basisTensorMap_val cylinders z f] at this
    exact this
  apply symmetricLaws.ketBoundaryIsos.partialComposition.product_dense_of_sectors partitionFunction traceFolds
    cylinders A B (sectors.rep m).obj preimage hD x
  intro p hp q hq
  obtain ⟨i,j,a,b,g,hg⟩ := symmetricLaws.product_factor sectors p hp q hq f
  have hx := symmetricLaws.fusionSummandVector_mem_of_decomposition sectors a b V (h i j a b) z g
  erw [← sectors.basisTensorMap_val cylinders z (g ≫ symmetricLaws.tensorMap a b), hg] at hx
  exact hx

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
