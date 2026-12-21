module

public import Wormholes.PrescribedSquare
public import Wormholes.OddConjugateLine
public import Wormholes.ConstantCylinderTraceValues

/-!
# An odd line detected by the ordinary trace and the super-trace

At A suppose all cylinders agree and ζ takes the values 1 and −1
on their ordinary trace and super-trace, respectively. Then ℋ̃_A
is an odd line. Given A ≃ Ā, the result of OddConjugateLine
applies. These are hypotheses about an abstract bordism category.
-/

@[expose] public noncomputable section

namespace Wormholes

universe h h' u v r a i
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}
  (L : BordismIdentities boundaryGeometry) (partitionFunction : PartitionFunction bordisms.reflection)

namespace BordismIdentities

/-- No realization of this ζ admits T with the square prescribed by
(ρ_{Ā}^∨)⁻¹ ∘ ρ_A. -/
theorem no_prescribed_square_of_trace_values {A : Obj} (e : boundaryOps.Iso A (bordisms.bar A))
    (f : bordisms.Hom A A) (hc : ∀ s hs, cylinders.atTime A s hs = f)
    (hp : partitionFunction.ζ (bordisms.bordismTrace f) = 1) (ha : partitionFunction.ζ (L.closure.str f) = -1) :
    ¬ Nonempty (QFTAdmittingPrescribedSquare.{h} L partitionFunction) := by
  rintro ⟨⟨N,hN⟩⟩
  have hu : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1 :=
    (congrArg partitionFunction.ζ (L.closure.supertrace_eq_trace_twist boundaryGeometry f)).symm.trans ha
  obtain ⟨x,hx,hspan,hodd⟩ := L.diagrams.oddLine_of_constantCylinder N A f hc hp hu
  exact L.hermitianStructure.no_prescribed_square_on_odd_line N L.diagrams e x hx hspan hodd hN

/-- Equivalently, the unitary family u in `HasParityCorrection`
does not exist for the reconstructed QFT. -/
theorem no_parity_correction_of_trace_values {A : Obj} (e : boundaryOps.Iso A (bordisms.bar A))
    (f : bordisms.Hom A A) (hc : ∀ s hs, cylinders.atTime A s hs = f)
    (hp : partitionFunction.ζ (bordisms.bordismTrace f) = 1) (ha : partitionFunction.ζ (L.closure.str f) = -1) :
    ¬ L.diagrams.HasParityCorrection (L.reconstructedQFT partitionFunction) :=
  fun h => L.no_prescribed_square_of_trace_values partitionFunction e f hc hp ha ((L.prescribed_square_iff
    partitionFunction).mpr h)

end BordismIdentities
end Bordisms
end Wormholes
