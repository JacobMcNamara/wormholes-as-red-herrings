module

public import Wormholes.PrefixMove
public import Wormholes.PassNatural

/-!
# Adjoining an independent system to a letter action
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
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}

namespace TensorInsertion
variable (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector)
  {V V' J O J' O' : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (v' : V'.HSProjector)
  (j : J.HSProjector) (o : O.HSProjector) (j' : J'.HSProjector) (o' : O'.HSProjector)
  (diagrams₂ : MorphismDiagrams X E x)

attribute [local irreducible] tensor eval matrixSpace

/-- A letter can be used in the second factor with arbitrary extra
indices in the first factor. This construction can be repeated. -/
def withPrefix (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k) :
    TensorInsertion symmetricLaws sectors K (diagrams₂.tensor symmetricLaws diagrams₁) where
  withFactor d := (d.1,A.withFactor d.2)
  withDual d := (d.1,A.withDual d.2)
  insertHom j o r d := A.passFirst k (x d.1) j o r d.2
  insertDualHom j o r d := A.passSecond k (x d.1) j o r d.2
  insertVector d := prefixVectorMap (A.insertVector d.2)
  insertDualVector d := prefixVectorMap (A.insertDualVector d.2)
  move a b := externalMove (A.move a.2 b.2)
  mem a b := A.external_mem diagrams₂ a.1 b.1 a.2 b.2
  matrixElement a b := externalMove_vector (A.move a.2 b.2)
    (A.insertVector a.2) (A.insertDualVector b.2) (A.matrixElement a.2 b.2)
  natural j o j' o' r r' c d h a := A.passFirst_natural k (x a.1) j o j' o' r r' c d h a.2
  eval_insertDual T _ _ j o r a b := A.external_eval_insertDual k j o diagrams₂ hs T r a.1 b.1 a.2 b.2


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
