module

public import Wormholes.SplitKernel
public import Wormholes.InsertionWithLeftFactor
public import Wormholes.OrthonormalInsertions

/-!
# Transport of the two kernel arguments under a letter action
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
  {E : ι → Type*} {B : κ → Type*} [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}

  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector)
  (r : symmetricLaws.prod K J ⟶ O) {i l : ι}

namespace TensorInsertion

def atSpectator (v : ι) (x : ∀ i, (X i).HSProjector) :=
  A.adjointPair (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector (x v)))
    (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector (x v)))
    (symmetricLaws.spectatorRef j k (x v) r)

theorem splitLeft_first (hi : symmetricLaws.DualityTensorIdentity (x i) k)
    (hl : symmetricLaws.DualityTensorIdentity (x l) k)
    (z : X l ⟶ X i) (a : κ) (f : J ⟶ symmetricLaws.prod (X i) (Y a)) (p : E i × B a → ℂ) (u : E i) :
    splitLeft (x := x) symmetricLaws diagrams o z (A.withFactor a) (A.passFirst k (x i) j o r a f)
      (prefixVectorMap (A.insertVector a) p) u =
      (A.atSpectator k j o r l x).forward (splitLeft (x := x) symmetricLaws diagrams j z a f p u) := by
  unfold splitLeft
  rw [← A.passFirst_external k (x i) (x l) j o hi hl, A.dualizeFirstOutput_passFirst]
  rfl

theorem splitRight_first (b : κ) (g : J ⟶ symmetricLaws.prod (X l) (Y b))
    (q : E l × B b → ℂ) (v : E l) :
    splitRight (x := x) symmetricLaws diagrams o (A.withFactor b) (A.passFirst k (x l) j o r b g)
      (prefixVectorMap (A.insertVector b) q) v =
      (A.atSpectator k j o r l x).forward (splitRight (x := x) symmetricLaws diagrams j b g q v) := by
  unfold splitRight
  rw [A.dualizeFirstOutput_passFirst]
  rfl

theorem splitRight_second (b : κ) (g : O ⟶ symmetricLaws.prod (X l) (Y b))
    (q : E l × B b → ℂ) (v : E l) :
    splitRight (x := x) symmetricLaws diagrams j (A.withDual b) (A.passSecond k (x l) j o r b g)
      (prefixVectorMap (A.insertDualVector b) q) v =
      (A.atSpectator k j o r l x).backward (splitRight (x := x) symmetricLaws diagrams o b g q v) := by
  unfold splitRight
  rw [A.dualizeFirstOutput_passSecond]
  rfl

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
