module

public import Wormholes.InsertionAdjoints

/-!
# Adjoint operations for a fusion arrow with any three supported letters
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}


namespace TensorInsertion
variable {I J O : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors I diagrams) (B' : TensorInsertion symmetricLaws sectors J
    diagrams) (C : TensorInsertion symmetricLaws sectors K diagrams)
  (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)

/-- A morphism K → I ⊗ J gives two maps on the indices of the kernel
for O. Each is adjoint to the other with respect to this kernel. -/
def fusionPair (f : K ⟶ symmetricLaws.prod I J) : diagrams.AdjointPair cylinders
    (symmetricLaws.integralSectorDimensions sectors) O O :=
  let jo := symmetricLaws.prodHSProjector j o
  let ijo := symmetricLaws.prodHSProjector i jo
  let r := symmetricLaws.tensorMap f (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom
  let output := C.adjointPair o ijo r
  let left := (A.adjointPair jo ijo (𝟙 _)).symm jo ijo
  let right := (B'.adjointPair o jo (𝟙 _)).symm o jo
  (output.trans left).trans right

theorem fusionPair_forward_label (f : K ⟶ symmetricLaws.prod I J) (p : diagrams.KernelIndex O) :
    ((A.fusionPair B' C i j o f).forward p).label = B'.withDual (A.withDual (C.withFactor p.label)) := rfl

theorem fusionPair_backward_label (f : K ⟶ symmetricLaws.prod I J) (p : diagrams.KernelIndex O) :
    ((A.fusionPair B' C i j o f).backward p).label = C.withDual (A.withFactor (B'.withFactor p.label)) := rfl

theorem fusionPair_adjoint (f : K ⟶ symmetricLaws.prod I J)
    (T : ∀ a, sectors.Resolution (Y a)) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T ((A.fusionPair B' C i
      j o f).forward p) q =
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p ((A.fusionPair B' C
      i j o f).backward q) :=
  (A.fusionPair B' C i j o f).adjoint T p q


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
