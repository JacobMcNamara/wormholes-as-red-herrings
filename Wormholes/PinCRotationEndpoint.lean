module

public import Wormholes.PinPlusRotationEndpoint
public import Wormholes.PinPlusRotationAction
public import Wormholes.PinCPhaseRotation
public import Wormholes.PinCBundle
public import Wormholes.PinCReduction

/-!
# Monodromy of rotations of the frame and the complex determinant line

The two individual rotations exchange sheets. Their simultaneous lift
closes. These statements concern every continuous lift on the closed
angle interval, for an arbitrary initial point of the coupled bundle.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  {M ChartIndex : Type*} [TopologicalSpace M] {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc
local notation "π" => bundleProject cocycle ho base hb hc
local notation "R" => Cocycle.act (cocycle.map (project V)) ho base hb (project_transition_continuous cocycle hc)

theorem rotation_endpoint (p q : (bundleCore).TotalSpace) (f : ℝ → pinC V)
    (hf : Continuous f) (hz : f 0 = 1) (γ : ℝ → (V ≃ₗᵢ[ℝ] V) × Circle)
    (he : ∀ t, project V (f t) = γ t) :
    RotationEndpoint (π) p (fun t => R (π p) (γ t)) q ↔ q = bundleAction p (f (2 * Real.pi)) := by
  have hcont : Continuous (fun t => bundleAction p (f t)) :=
    (cocycle.continuous_act ho base hb hc).comp (continuous_const.prodMk hf)
  refine rotationEndpoint_iff (bundleProject_covering cocycle ho base hb hc) _ hcont ?_ ?_ q
  · rw [hz, Cocycle.act_one]
  · intro t
    rw [bundleProject_act, he]

theorem phase_endpoint (p q : (bundleCore).TotalSpace) :
    RotationEndpoint (π) p (fun t => R (π p) (1, Circle.exp t)) q ↔ q = bundleAction p (deck V) := by
  rw [rotation_endpoint cocycle ho base hb hc p q (phaseLift V) continuous_phaseLift phaseLift_zero _
    project_phaseLift, phaseLift_full]

variable (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

local notation "r" => rotationLift v w hv hw hvw
local notation "k" => (fun t : ℝ => incl V (r t))

theorem rotation_project (t : ℝ) : project V (k t) = (planeRotation v w t, 1) :=
  Prod.ext (rotationLift_projects v w hv hw hvw t) (determinantCharacter_incl _)

theorem rotation_mem (t : ℝ) : k t ∈ spinC V :=
  (mem_spinC _).mpr (rotationLift_det v w hv hw hvw t)

theorem phase_mem (t : ℝ) : phaseLift V t ∈ spinC V := by
  rw [mem_spinC, phaseLift, frame_phase]
  exact LinearMap.det_id

include hv hw hvw

theorem frame_endpoint (p q : (bundleCore).TotalSpace) :
    RotationEndpoint (π) p (fun t => R (π p) (planeRotation v w t, 1)) q ↔ q = bundleAction p (deck V) := by
  have h₀ : incl V (r 0) = 1 := by rw [rotationLift_zero, map_one]
  rw [rotation_endpoint cocycle ho base hb hc p q (k)
    (continuous_incl.comp (continuous_rotationLift v w hv hw hvw)) h₀ _
      (rotation_project v w hv hw hvw), rotationLift_full]
  rfl

theorem simultaneous_endpoint (p q : (bundleCore).TotalSpace) :
    RotationEndpoint (π) p (fun t => R (π p) (planeRotation v w t, Circle.exp t)) q ↔ q = p := by
  let f (t : ℝ) := incl V (r t) * phaseLift V t
  have h₀ : f 0 = 1 := by unfold f; rw [rotationLift_zero, map_one, phaseLift_zero, one_mul]
  have hf : Continuous f := (continuous_incl.comp
    (continuous_rotationLift v w hv hw hvw)).mul continuous_phaseLift
  have he : ∀ t, project V (f t) = (planeRotation v w t, Circle.exp t) := by
    intro t
    unfold f; rw [map_mul, rotation_project, project_phaseLift, Prod.mk_mul_mk, mul_one, one_mul]
  have h₁ : f (2 * Real.pi) = 1 := by
    unfold f; rw [rotationLift_full, phaseLift_full]
    exact deck_square
  rw [rotation_endpoint cocycle ho base hb hc p q f hf h₀ _ he, h₁, Cocycle.act_one]

end Wormholes.PinPlus.PinC
