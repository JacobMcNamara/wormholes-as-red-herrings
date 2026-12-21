module

public import Wormholes.IntervalLeft
public import Wormholes.IntervalRight
public import Wormholes.IntervalContraction
public import Wormholes.IntervalKetIdentities
public import Wormholes.GeometricCylinderContractions

/-!
# The two cylinder tests on all finite sets of signed points
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

theorem left_contraction (A : SignedPoints) :
    IntervalDiagram.comp (IntervalDiagram.dag (leftInsert A))
      (IntervalDiagram.post (ops.exchangeOuterLeft A A.bar) (leftInsert A)) = IntervalDiagram.ident A.pt :=
  Snake.contract (left_first A) (left_last A)

theorem right_contraction (A : SignedPoints) :
    IntervalDiagram.comp (IntervalDiagram.dag (rightInsert A))
      (IntervalDiagram.post (ops.exchangeOuterRight A A.bar) (rightInsert A)) = IntervalDiagram.ident A.pt :=
  Snake.contract_right (right_last A) (right_first A)

theorem at_cylinder (A : SignedPoints) (t : ℝ) :
    (cylinders.collars thermal).cyl A t = IntervalDiagram.ident A.pt := cyl_eq A t

theorem cylinderContractions :
    Bordisms.CylinderContractions (bordisms := sys) (cylinders := cylinders) (ht := thermal)
      (conjugation := conjData) geometry := by
  constructor
  · intro A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.leftContraction]
    simp only [at_cylinder]
    exact left_contraction A
  · intro L A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.rightContraction]
    simp only [at_cylinder]
    exact right_contraction A

end Wormholes.PinPair.IntervalModel
