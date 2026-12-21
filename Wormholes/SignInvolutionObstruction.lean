module

public import Wormholes.SignHermitianStructure
public import Wormholes.SignPartition
public import Wormholes.OddLineTraces

/-!
# The obstruction to 𝒯̂_{Ā} 𝒯̂_A = 1 at a single point
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData Bordisms

universe h
def reflectionIso : ops.Iso SignedPoints.single SignedPoints.single.bar :=
  Signed.ident SignedPoints.single.pt

def pointCylinder : sys.Hom SignedPoints.single SignedPoints.single := Arrow.id _

theorem constant_pointCylinder (s : ℝ) (hs : 0 < s) :
    cylinders.atTime SignedPoints.single s hs = pointCylinder := rfl

theorem thermal_value : partition.ζ (sys.bordismTrace pointCylinder) = 1 := by
  change (((1 : ℤˣ) : ℤ) : ℂ) = 1
  simp

theorem twist_value :
    partition.ζ (sys.bordismTrace (ops.post (ops.twist SignedPoints.single) pointCylinder)) = -1 := by
  change ((sc (ops.post (ops.twist SignedPoints.single) pointCylinder) : ℤ) : ℂ) = -1
  erw [sc_post, det_twist, SignedPoints.paritySign_single]
  change (((-1 * 1 : ℤˣ) : ℤ) : ℂ) = -1
  simp

/-- For every choice of bordism identities for these operations, the ordinary trace
and super-trace values of the singleton are forced to be opposite. -/
theorem supertrace_value {E : ops.BoundaryGeometry.{0}} (L : BordismIdentities E) :
    partition.ζ (L.closure.str pointCylinder) = -1 := by
  erw [L.closure.supertrace_eq_trace_twist E]
  exact twist_value

/-- Even allowing a new choice of 𝒯̂, the condition 𝒯̂_{Ā} 𝒯̂_A = 1
is inconsistent with this partition function on these signed operations. -/
theorem no_prescribed_square {E : ops.BoundaryGeometry.{0}} (L : BordismIdentities E) :
    ¬ Nonempty (BordismIdentities.QFTAdmittingPrescribedSquare.{h} L partition) :=
  L.no_prescribed_square_of_trace_values partition reflectionIso pointCylinder constant_pointCylinder thermal_value
    (supertrace_value L)

end Wormholes.SignModel
