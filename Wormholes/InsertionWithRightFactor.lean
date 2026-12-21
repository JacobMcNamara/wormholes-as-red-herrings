module

public import Wormholes.RightTensorInsertionEvaluation

/-!
# Adjoining a trailing system to a letter action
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

/-- A letter can be used in the first factor with arbitrary extra
indices in the second factor. This construction can be repeated. -/
def withSuffix (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k) :
    TensorInsertion symmetricLaws sectors K (diagrams₁.tensor symmetricLaws diagrams₂) where
  withFactor d := (A.withFactor d.1,d.2)
  withDual d := (A.withDual d.1,d.2)
  insertHom j o r d := A.trailFirst k (x d.2) j o r d.1
  insertDualHom j o r d := A.trailSecond k (x d.2) j o r d.1
  insertVector d := suffixVectorMap (A.insertVector d.1)
  insertDualVector d := suffixVectorMap (A.insertDualVector d.1)
  move a b := trailingMove (A.move a.1 b.1)
  mem a b := A.trailing_mem diagrams₂ a.2 b.2 a.1 b.1
  matrixElement a b := trailingMove_vector (A.move a.1 b.1)
    (A.insertVector a.1) (A.insertDualVector b.1) (A.matrixElement a.1 b.1)
  natural j o j' o' r r' c d h a := A.trailFirst_natural k (x a.2) j o j' o' r r' c d h a.1
  eval_insertDual T _ _ j o r a b := A.trailing_eval_insertDual k j o diagrams₂ hs T r a.2 b.2 a.1 b.1


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
