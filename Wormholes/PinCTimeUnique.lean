module

public import Wormholes.PinCTimeVertical
public import Wormholes.PinCTimePath

/-!
# Intrinsic uniqueness of the coupled time transport

With the frame held fixed in the time coordinates and the line
horizontal, the initial value determines the entire lifted path.
The proof does not assume an initial square root of a line phase.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (c : Tube V VectorSpace cover b)

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb

local notation "horizontalLift" => c.horizontal base hb

local notation "z₀" => zeroTime c.width
local notation "m" => c.parallelTransportTo base hb
local notation "τ" => realTime c.width

theorem path_horizontal_unique (i : ChartIndex) (f : Times b → (collarCore).TotalSpace)
    (hf : Continuous f) (hproj : ∀ t, (f t).proj = (t, (f z₀).proj.2))
    (hi : (f z₀).proj.2 ∈ cover i)
    (hframe : ∀ t, frame V (((collarCore).localTriv i (f t)).2) =
      frame V (((collarCore).localTriv i (f z₀)).2))
    (hz : ∀ s ∈ Ioo (-b) b, horizontalLift i (f ∘ τ) s) : f = m (f z₀) := by
  apply c.path_eq_parallelTransportTo base hb i f hf hproj hi hframe
  intro t
  have he : inChart (c.chart i) (f z₀).proj = (0,c.chart i (f z₀).proj.2) :=
    Prod.ext (congrArg (fun y : Times b × M => y.1.val) (hproj z₀)) rfl
  rw [he]
  exact c.line_of_vertical base hb i f _ hi hproj hz t

theorem existsUnique_horizontal (i : ChartIndex) (p : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (h₀ : p.proj.1 = z₀) :
    ∃! f : Times b → (collarCore).TotalSpace, f z₀ = p ∧ Continuous f ∧
      (∀ t, (f t).proj = (t, p.proj.2)) ∧
      (∀ t, frame V (((collarCore).localTriv i (f t)).2) = frame V (((collarCore).localTriv i p).2)) ∧
      (∀ s ∈ Ioo (-b) b, horizontalLift i (f ∘ τ) s) := by
  refine ⟨m p, ⟨?_, ?_, c.parallelTransportTo_proj base hb p, fun t => c.parallelTransportTo_frame base hb
    i p t hp,
    fun _ hs => c.parallelTransportTo_vertical base hb i p hp h₀ hs⟩, ?_⟩
  · rw [← h₀, parallelTransportTo_self]
  · exact (c.continuous_parallelTransportTo base hb).comp (continuous_const.prodMk continuous_id)
  · rintro f ⟨he,hf,hq,hg,hz⟩
    subst p
    exact c.path_horizontal_unique base hb i f hf hq hp hg hz

end Wormholes.PinPlus.PinC.Tube
