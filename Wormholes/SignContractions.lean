module

public import Wormholes.SignScalar
public import Wormholes.GeometricCylinderContractions

/-!
# Cylinder contraction tests in the signed model

The ordinary crossings and the twist cancel in each reversal. The two
ket bordisms of the cylinders contribute the same sign, whose square is one.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData

@[simp]
theorem sc_cylinder (A : SignedPoints) (t : ℝ) :
    sc ((cylinders.collars thermal).cyl A t) = 1 := by
  change sc (cylinders.cyl A t) = 1
  rw [cyl_eq]
  rfl

@[simp]
theorem det_exchangeOuterLeft (A : SignedPoints) :
    det (ops.exchangeOuterLeft A A.bar) = 1 := by
  simp only [BoundaryOps.exchangeOuterLeft, BoundaryOps.twistedSwap, det_comp,
    det_reassoc, det_pair, det_ident, det_swap, det_twist, one_mul]
  change (crossing A.pointCount A.pointCount * parity A.pointCount) * crossing (A.pointCount +
    A.pointCount) A.pointCount = 1
  rw [crossing_comm (A.pointCount + A.pointCount) A.pointCount, crossing_add, crossing_diag]
  simp only [Int.units_mul_self, one_mul]

@[simp]
theorem det_exchangeOuterRight (A : SignedPoints) :
    det (ops.exchangeOuterRight A A.bar) = 1 := by
  simp only [BoundaryOps.exchangeOuterRight, BoundaryOps.twistedSwap, det_comp,
    det_assoc, det_pair, det_ident, det_swap, det_twist, one_mul, mul_one]
  change (crossing A.pointCount A.pointCount * parity A.pointCount) * crossing A.pointCount (A.pointCount +
    A.pointCount) = 1
  rw [crossing_add, crossing_diag]
  simp only [Int.units_mul_self, one_mul]

/-- Both orientations of the source cylinder contraction hold for the actual
signed boundary permutations and scalar bordism operations. -/
theorem cylinderContractions (E : ops.BoundaryGeometry.{0}) :
    Bordisms.CylinderContractions (bordisms := sys) (cylinders := cylinders) (ht := thermal) (conjugation :=
      conjData) E := by
  constructor
  · intro A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.leftContraction]
    apply sc_ext
    simp only [BoundaryOps.insertLeft, sc_comp, sc_dag, sc_post, sc_pair,
      sc_ketBordism, det_unitL, sc_cylinder, mul_one]
    change A.ketSign * (det (ops.exchangeOuterLeft A A.bar) * A.ketSign) = 1
    rw [det_exchangeOuterLeft, one_mul, Int.units_mul_self]
  · intro L A s t _ _
    dsimp only [BoundaryOps.CollarContraction.contract, BoundaryOps.BoundaryGeometry.rightContraction]
    apply sc_ext
    simp only [BoundaryOps.insertRight, sc_comp, sc_dag, sc_post, sc_pair,
      sc_ketBordism, det_unitR, sc_cylinder, one_mul, mul_one]
    change A.ketSign * (det (ops.exchangeOuterRight A A.bar) * A.ketSign) = 1
    rw [det_exchangeOuterRight, one_mul, Int.units_mul_self]

end Wormholes.SignModel
