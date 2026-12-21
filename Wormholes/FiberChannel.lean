module

public import Wormholes.FiberPure
public import Wormholes.GeneratorInclusion
public import Wormholes.SectorDecompositionSum

/-!
# The completed product evaluated on arbitrary supported arrows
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

theorem fiberPure_basisTensor (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) :
    symmetricLaws.fiberPure sectors tensorators X.obj Y.obj (sectors.basisTensor cylinders a f)
      (sectors.basisTensor cylinders b g) = symmetricLaws.tensoratorOnBasis sectors tensorators a b f g := by
  have h := symmetricLaws.fiberPure_basic sectors tensorators X.obj Y.obj ⟨i,a,f ≫
    imageι partitionFunction traceFolds X⟩
    ⟨j,b,g ≫ imageι partitionFunction traceFolds Y⟩
  dsimp only [SectorRepresentatives.basic, tensorBasic] at h
  erw [sectors.basisTensor_inclusion, sectors.basisTensor_inclusion,
    symmetricLaws.tensoratorOnBasis_inclusion] at h
  exact h

theorem fiberPure_tensoratorComponents (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (s : Finset sectors.Index)
    (hs : ∀ p : symmetricLaws.FusionBasisIndex sectors i j, symmetricLaws.outputSector sectors i j p ∈ s) :
    symmetricLaws.fiberPure sectors tensorators X.obj Y.obj (sectors.basisTensor cylinders a f)
      (sectors.basisTensor cylinders b g) =
    ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, sectors.basisTensor cylinders z
      (symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap f g) := by
  rw [symmetricLaws.fiberPure_basisTensor]
  unfold tensoratorOnBasis
  rw [Fintype.sum_sigma]
  exact ((symmetricLaws.fusionDecomposition sectors i j).sum_by_label (symmetricLaws.tensorMap f g)
    (sectors.d cylinders)
    (fun p r => (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun m z => sectors.basisTensorLinear cylinders (i := m) z) s hs).symm

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
