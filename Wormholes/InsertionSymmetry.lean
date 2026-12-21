module

public import Wormholes.OrthonormalInsertions
public import Wormholes.HeadSwap

/-!
# A graded exchange identity for two possibly different letters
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

  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector)
  (r : symmetricLaws.prod K J ⟶ O) {i l : ι}

namespace TensorInsertion
variable {I : ProjectorImage bordisms partitionFunction traceFolds} (B' : TensorInsertion symmetricLaws
  sectors I diagrams) (i' : I.HSProjector)

/-- Insert a letter and retain its whole reference factor. -/
def insertFactor (p : diagrams.KernelIndex J) : diagrams.KernelIndex (symmetricLaws.prod K J) :=
  (A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p

/-- Compare the two orders of insertion after exchanging their
reference factors. Equality is required in the kernel. -/
def Exchanges (e : ℂ) : Prop :=
  ∀ (T : ∀ a, sectors.Resolution (Y a)) {J : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector)
    (p : diagrams.KernelIndex J) (q : diagrams.KernelIndex (symmetricLaws.prod I (symmetricLaws.prod K J))),
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.headSwap k i' j).hom).forward
        (A.insertFactor k (symmetricLaws.prodHSProjector i' j) (B'.insertFactor i' j p))) q =
      e * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (B'.insertFactor i' (symmetricLaws.prodHSProjector k j) (A.insertFactor k j p)) q

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
