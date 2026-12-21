module

public import Wormholes.PinCTimeDependentCoframes
public import Wormholes.PinCStripMetric
public import Wormholes.PinCStripLift

/-!
# The normalized Pin⁺ lift of a time-dependent coframe

Transport to the central coframe is orthogonal because the metric is
static. On each chart its lift is uniquely fixed by identity on the
central slice. This argument works on disconnected charts as well.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (coframes : TimeDependentCoframes V VectorSpace cover b)

local notation "z₀" => zeroTime coframes.width


/-- The gauge fixes the isometric coframe to its value at time zero. -/
def FixesFrame (i : ChartIndex) (u : Times b × M → pinPlus V) : Prop :=
  ContinuousOn u (tubeSets cover b i) ∧
  (∀ x ∈ cover i, u (z₀,x) = 1) ∧
  (∀ p : Times b × M, p.2 ∈ cover i → ∀ v,
    pinProjection V (u p) (coframes.coframeAt i p v) = coframes.coframeAt i (z₀,p.2) v)

theorem exists_frameLift (i : ChartIndex) : ∃ u, coframes.FixesFrame i u := by
  obtain ⟨q,hq,h₀,he⟩ := strip_metric (coframes.metric i) (coframes.coframeAt i) (coframes.coframe i)
    (coframes.isometry i)
  obtain ⟨l,hl,hs,hp⟩ := strip_lift coframes.width pinProjection_covering (1 : pinPlus V)
    q hq (fun x hx => (h₀ x hx).trans (map_one _).symm)
  exact ⟨l,hl,hs,fun p hx v => by rw [hp p hx]; exact he p hx v⟩

theorem frameLift_unique (i : ChartIndex) {u v : Times b × M → pinPlus V}
    (hu : coframes.FixesFrame i u) (hv : coframes.FixesFrame i v) :
    ∀ p, p.2 ∈ cover i → u p = v p := by
  apply strip_lift_unique coframes.width pinProjection_covering hu.1 hv.1
    (fun x hx => (hu.2.1 x hx).trans (hv.2.1 x hx).symm)
  intro p hx
  apply LinearIsometryEquiv.ext
  intro w
  obtain ⟨y,rfl⟩ := (coframes.coframeAt i p).surjective w
  exact (hu.2.2 p hx y).trans (hv.2.2 p hx y).symm

def frameLift (i : ChartIndex) := (coframes.exists_frameLift i).choose

theorem frameLift_fixes (i : ChartIndex) : coframes.FixesFrame i (coframes.frameLift i) :=
  (coframes.exists_frameLift i).choose_spec

def gauge (i : ChartIndex) (p : Times b × M) : pinC V := incl V (coframes.frameLift i p)

theorem continuous_gauge (i : ChartIndex) : ContinuousOn (coframes.gauge i) (tubeSets cover b i) :=
  continuous_incl.comp_continuousOn (coframes.frameLift_fixes i).1

theorem gauge_start (i : ChartIndex) (x : M) (hx : x ∈ cover i) : coframes.gauge i (z₀,x) = 1 := by
  rw [gauge, (coframes.frameLift_fixes i).2.1 x hx, map_one]

theorem gauge_line (i : ChartIndex) (p : Times b × M) : determinantCharacter V (coframes.gauge i p) = 1 :=
    determinantCharacter_incl _

theorem gauge_frame (i : ChartIndex) (p : Times b × M) (hp : p.2 ∈ cover i) (v : ℝ × VectorSpace) :
    frame V (coframes.gauge i p) (coframes.coframeAt i p v) = coframes.coframeAt i (z₀,p.2) v :=
  (coframes.frameLift_fixes i).2.2 p hp v

theorem gauge_frame_change (i j : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i ∩ cover j) :
    frame V (coframes.gauge j p) * frame V (coframes.atlas.transition i j p) =
      frame V (coframes.atlas.transition i j (z₀,p.2)) * frame V (coframes.gauge i p) := by
  apply LinearIsometryEquiv.ext
  intro w
  obtain ⟨⟨r,v⟩,rfl⟩ := (coframes.coframeAt i p).surjective w
  change frame V (coframes.gauge j p) (frame V _ (coframes.coframeAt i p (r,v))) =
    frame V _ (frame V (coframes.gauge i p) (coframes.coframeAt i p (r,v)))
  rw [coframes.frame_change i j p hx, coframes.gauge_frame j p hx.2, coframes.gauge_frame i p hx.1,
    coframes.frame_change i j (z₀,p.2) hx]

end Wormholes.PinPlus.PinC.TimeDependentCoframes
