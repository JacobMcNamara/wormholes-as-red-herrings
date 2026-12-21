module

public import Wormholes.ConstantCylinderOddLine
public import Wormholes.BordismReconstruction

/-!
# A constant cylinder with trace 1 and super-trace −1

These are the values in (6.21) for the two spin circles. The
implication below applies whenever the given bordisms and partition
function satisfy the stated hypotheses.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData

namespace Bordisms.Diagrams

variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)} {boundaryGeometry :
    boundaryOps.BoundaryGeometry.{a}}
  (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms.reflection}
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

include Y

/-- If C_A(t) = f for every t > 0, the two trace values force
ℋ̃_A to be an odd line. -/
theorem oddLine_of_constantCylinder (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ (s : ℝ) (hs : 0 < s), cylinders.atTime A s hs = f)
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1) :
    ∃ x : 𝒵.evolution.stateSpace A, ‖x‖ = 1 ∧ (∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x) ∧
      (𝒵.grade A).parity x = -x := by
  apply 𝒵.oddLine_of_constantCylinder Y.laws.toGluingIdentities boundaryGeometry.twistLaws A f ?_ htrace htwist
  intro s hs
  change cylinders.cyl A s = f
  rw [cylinders.cyl_pos A s hs, hc s hs]

end Bordisms.Diagrams
end Wormholes
