module

public import Wormholes.PinCTimeDependentCoframes
public import Wormholes.PinPlusNormal
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The choice of normal determined by time-dependent coframes

On the central slice the positive lapse is the norm of the time
vector. This gives both smoothness of the normalized field and its
transition law in any atlas with the same central transitions.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open scoped Manifold ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M} (coframes : TimeDependentCoframes V VectorSpace cover b)
  {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]

local notation "t₀" => zeroTime coframes.width

theorem smooth_lapseNormal (i : ChartIndex)
    (hs : ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (t₀,x) (1,0)) (cover i)) :
    ContMDiffOn smoothModel 𝓘(ℝ, V) ∞
      (fun x => lapseNormal (coframes.coframeAt i (t₀,x)).toLinearEquiv ((coframes.metric i).lapse x))
        (cover i) := by
  let f := fun x => coframes.coframeAt i (t₀,x) (1,0)
  have h : ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ ((fun v : V => ‖v‖⁻¹ • v) ∘ f) (cover i) := by
    intro x hx
    have hn : ‖f x‖ ≠ 0 := by
      rw [show ‖f x‖ = _ from coframes.lapse_norm i (t₀,x) hx]
      exact ((coframes.metric i).lapse_pos hx).ne'
    have hd : ContDiffAt ℝ ∞ (fun v : V => ‖v‖⁻¹ • v) (f x) :=
      ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp hn)).inv hn).smul contDiffAt_id
    exact hd.contMDiffAt.comp_contMDiffWithinAt x (hs x hx)
  refine h.congr (fun x hx => ?_)
  change ((coframes.metric i).lapse x)⁻¹ • f x = ‖f x‖⁻¹ • f x
  rw [show ‖f x‖ = _ from coframes.lapse_norm i (t₀,x) hx]

variable (cocycle : Cocycle cover (pinC V))

def sliceNormal (ha : ∀ i j x, x ∈ cover i ∩ cover j →
    cocycle.transition i j x = coframes.atlas.transition i j (t₀,x))
    (hs : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (t₀,x) (1,0)) (cover i)) :
    UnitNormal smoothModel (cocycle.map (frame V)) where
  coord i x := lapseNormal (coframes.coframeAt i (t₀,x)).toLinearEquiv ((coframes.metric i).lapse x)
  unit i x hx := lapseNormal_unit _ _ ((coframes.metric i).lapse_pos hx) (coframes.lapse_norm i (t₀,x) hx)
  smooth i := coframes.smooth_lapseNormal i (hs i)
  change i j x hx := by
    rw [Cocycle.transition_map, ha i j x hx, lapseNormal, lapseNormal, map_smul,
      coframes.lapse_change i j x hx]
    exact congrArg (fun v : V => ((coframes.metric j).lapse x)⁻¹ • v) (coframes.time_change i j (t₀,x) hx)

theorem sliceNormal_coord (ha : ∀ i j x, x ∈ cover i ∩ cover j →
    cocycle.transition i j x = coframes.atlas.transition i j (t₀,x))
    (hs : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (t₀,x) (1,0)) (cover i))
    (i : ChartIndex) (x : M) :
    (coframes.sliceNormal cocycle ha hs).coord i x =
      lapseNormal (coframes.coframeAt i (t₀,x)).toLinearEquiv ((coframes.metric i).lapse x) := rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes
