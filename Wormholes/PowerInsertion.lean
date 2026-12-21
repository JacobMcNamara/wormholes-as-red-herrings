module

public import Wormholes.PowerRaise
public import Wormholes.InsertionKernel

/-!
# All the powers of one simple sector support its letter operations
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams

attribute [local irreducible] mixedPowerDiagrams MorphismDiagrams.eval MorphismDiagrams.matrixSpace

/-- Positive and negative insertions for arbitrary amplitudes and probes.
No normalization of the letter vector is needed. -/
def powerInsertion (w : Fin (sectors.d cylinders i) → ℂ) :
    TensorInsertion symmetricLaws sectors (sectors.rep i) (symmetricLaws.mixedPowerDiagrams sectors unitorLaws
      twistLaws i tri hi hc hp hh) where
  withFactor a := (a.1,a.2+1)
  withDual b := (b.1+1,b.2)
  insertHom j o r a := symmetricLaws.powerPositive sectors i j o r a.1 a.2
  insertDualHom j o r b := symmetricLaws.powerNegative sectors i j o r b.1 b.2
  insertVector a := mixedInsertVector (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a.1 a.2 w
  insertDualVector b := mixedInsertDualVector (symmetricLaws.sign twistLaws sectors i)
    (sectors.d cylinders i) b.1 b.2 w
  move a b := mixedPowerTransposeLinear (symmetricLaws.sign twistLaws sectors i)
    (sectors.d cylinders i) a.1 b.1 a.2 b.2
  mem a b := symmetricLaws.mixedPowerTranspose_mem sectors unitorLaws twistLaws i tri hi hc hp hh a.1 b.1 a.2 b.2
  matrixElement a b M p q := mixedPowerTranspose_vector _ (symmetricLaws.sign_sq twistLaws sectors i) _ a.1
    b.1 a.2 b.2 M p q w
  natural j o j' o' r r' c d h a := symmetricLaws.powerFirstTo_natural sectors i j o j' o' r r' c d h a.1 a.2
  eval_insertDual T _ _ j o r a b := symmetricLaws.powerRaise_eval_insertDual sectors unitorLaws twistLaws
    i tri hi hc hp hh j o r T a.1 b.1 a.2 b.2


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
