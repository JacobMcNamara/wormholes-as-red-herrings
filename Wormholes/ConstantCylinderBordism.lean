module

public import Wormholes.ConstantCylinderTwist
public import Wormholes.BordismCollars

/-!
# The action of θ_A when C_A(t) is constant in t > 0

We specialize the argument to bordisms with their boundary
identifications. The hypotheses include the single contraction
identity and |θ_A ∘ f⟩_Bord = (θ_A ⊔ 1) ∘ |f⟩_Bord at the given f.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r i h

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData

namespace Bordisms

variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {partitionFunction : PartitionFunction bordisms.reflection}
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- The two trace values give a unit vector spanning ℋ̃_A on
which θ̂_A acts by −1. -/
theorem line_neg_twist_of_constantCylinder (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ (s : ℝ) (hs : 0 < s), cylinders.atTime A s hs = f)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (bordisms.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A)
      (boundaryOps.ident (bordisms.bar A))) (bordisms.ketBordism A A f) =
      bordisms.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1) :
    ∃ x : 𝒵.evolution.stateSpace A, ‖x‖ = 1 ∧ (∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x) ∧
      𝒵.map (boundaryOps.twist A) x = -x := by
  apply 𝒵.line_neg_twist_of_constantCylinder A f ?_ hcontraction hket_twist htrace htwist
  intro s hs
  change cylinders.cyl A s = f
  rw [cylinders.cyl_pos A s hs, hc s hs]

end Bordisms
end Wormholes
