module

public import Wormholes.TestPairing
public import Wormholes.MixedPowerDegreeZero

/-!
# Symmetric operators on formal sums of represented states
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


open MatrixDiagrams

variable {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
  (T : ∀ d, sectors.Resolution (symmetricLaws.mixedPower sectors i d)) (resolution : sectors.Resolution O)
  (r : symmetricLaws.prod (sectors.rep i) O ⟶ O) (w : Fin (sectors.d cylinders i) → ℂ)

def stateAction : Bool → symmetricLaws.MixedPowerKernelIndex sectors i O → symmetricLaws.MixedPowerKernelIndex
    sectors i O
  | false => symmetricLaws.stateFirst sectors twistLaws i o r w
  | true => symmetricLaws.stateSecond sectors twistLaws i o r w

abbrev orientedForm :=
  (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).statePairing
    (symmetricLaws.stateTest sectors i o T resolution)

theorem orientedForm_positive (p : symmetricLaws.MixedPowerKernelIndex sectors i O →₀ ℝ) :
    0 ≤ symmetricLaws.orientedForm sectors unitorLaws twistLaws i tri hi hc hp hh o T resolution p p :=
  (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).statePairing_nonneg _ p

theorem orientedForm_normalized :
    let x := Finsupp.single (symmetricLaws.emptyState sectors i) (1 : ℝ)
    symmetricLaws.orientedForm sectors unitorLaws twistLaws i tri hi hc hp hh
      (symmetricLaws.mixedPowerHSProjector sectors i (0,0)) T (T (0,0)) x x = 1 :=
  ((symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).statePairing_single
    (symmetricLaws.stateTest sectors i (symmetricLaws.mixedPowerHSProjector sectors i (0,0)) T (T (0,0)))
      (symmetricLaws.emptyState sectors i)
      (symmetricLaws.emptyState sectors i)).trans (symmetricLaws.emptyState_normalized sectors unitorLaws
        twistLaws i tri hi hc hp hh T)

theorem stateAction_symmetric (p q : symmetricLaws.MixedPowerKernelIndex sectors i O →₀ ℝ) :
    symmetricLaws.orientedForm sectors unitorLaws twistLaws i tri hi hc hp hh o T resolution (stateOp
      (symmetricLaws.stateAction sectors twistLaws i o r w) p) q =
      symmetricLaws.orientedForm sectors unitorLaws twistLaws i tri hi hc hp hh o T resolution p (stateOp
        (symmetricLaws.stateAction sectors twistLaws i o r w) q) :=
  (symmetricLaws.mixedPowerMatrices sectors unitorLaws twistLaws i tri hi hc hp hh T).stateOp_symmetric
    (symmetricLaws.stateTest sectors i o T resolution) (symmetricLaws.stateAction sectors twistLaws i o r w)
    (symmetricLaws.mixedPowerIndex_adjoint sectors unitorLaws twistLaws i tri hi hc hp hh o T resolution r w) p q


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
