module

public import Wormholes.IntervalHermitianStructure
public import Wormholes.IntervalClosure
public import Wormholes.IntervalInvolutionObstruction
public import Wormholes.OddLineTraces

/-!
# Which square is prescribed in the signed interval example?

For the original conjugation in this example (ρ_{Ā}^∨)⁻¹ ∘ ρ_A
acts by the identification A = Ā̄. Demanding that square is equivalent
to asking for a natural involution. The trace and super-trace at a
single point rule this out. See IntervalNormalConjugation for the
calculation with the Pin⁺ convention.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

open Bordisms
universe h

theorem hasInvolutiveAntiunitary_iff (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar)
    (𝒵 : FunctorialQFT.{h} ops partition) :
    HasInvolutiveAntiunitary 𝒵 ↔ (hermitianStructure m).HasAntiunitaryWithPrescribedSquare 𝒵 := by
  constructor
  · rintro ⟨T,hn,hs⟩
    exact ⟨T,hn,fun A x => (hs A x).trans (map_doubleConjugation 𝒵 A x).symm⟩
  · rintro ⟨T,hn,hs⟩
    exact ⟨T,hn,fun A x => (hs A x).trans (map_doubleConjugation 𝒵 A x)⟩

theorem point_constant (s : ℝ) (hs : 0 < s) : cylinders.atTime SignedPoints.single s hs = point := rfl

theorem supertrace_value : partition.ζ (closure.str point) = -1 := by
  change Circles.ζ (IntervalDiagram.trace 1 (IntervalDiagram.ident (Fin 1))) = -1
  exact point_test.2.2.2

theorem no_prescribed_square {E : ops.BoundaryGeometry.{0}} (L : BordismIdentities E) :
    ¬ Nonempty (BordismIdentities.QFTAdmittingPrescribedSquare.{h} L partition) := by
  apply L.no_prescribed_square_of_trace_values partition forward point point_constant values.1
  erw [L.closure.supertrace_eq_trace_twist E]
  exact values.2

end Wormholes.PinPair.IntervalModel
