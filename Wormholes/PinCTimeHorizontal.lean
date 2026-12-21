module

public import Wormholes.PinCTimeEquiv
public import Wormholes.GermTemporalOverlap

/-!
# Chart independence of the complex determinant line's horizontal lift equation

A path in the coupled bundle gives a spatial and time coordinate path
and a circle path in each chart. Continuity of the projected path keeps
it in an overlap near the parameter under consideration. The transition
law then converts the horizontal equation in one chart into the other.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.Spatial.Germ.Cylinder

theorem horizontalAt_congr {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
    {A : (ℝ × VectorSpace) → (ℝ × VectorSpace) →L[ℝ] ℝ} {p q : ℝ → ℝ × VectorSpace} {z w : ℝ → Circle} {s : ℝ}
    (hx : p =ᶠ[𝓝 s] q) (hz : z =ᶠ[𝓝 s] w) :
    HorizontalAt A p z s ↔ HorizontalAt A q w s := by
  have hv : (fun r => (z r : ℂ)) =ᶠ[𝓝 s] (fun r => (w r : ℂ)) := by
    filter_upwards [hz] with r hr
    rw [hr]
  unfold HorizontalAt
  rw [hx.eq_of_nhds, hx.deriv_eq, hz.eq_of_nhds, hv.hasDerivAt_iff]

end Wormholes.Spatial.Germ.Cylinder

namespace Wormholes.PinPlus.PinC.Tube

open Wormholes.Spatial.Germ.Cylinder

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb

def basePath (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (r : ℝ) : ℝ × VectorSpace :=
  inChart (c.chart i) (p r).proj

def linePath (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (r : ℝ) : Circle :=
  determinantCharacter V (((collarCore).localTriv i (p r)).2)

def horizontal (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (s : ℝ) : Prop :=
  HorizontalAt (c.connectionForm i) (c.basePath base hb i p) (c.linePath base hb i p) s

theorem horizontal_congr (i : ChartIndex) {p q : ℝ → (collarCore).TotalSpace} {s : ℝ}
    (hx : c.basePath base hb i p =ᶠ[𝓝 s] c.basePath base hb i q)
    (hz : c.linePath base hb i p =ᶠ[𝓝 s] c.linePath base hb i q) :
    c.horizontal base hb i p s ↔ c.horizontal base hb i q s :=
  horizontalAt_congr hx hz

theorem linePath_change (i j : ChartIndex) {p : ℝ → (collarCore).TotalSpace} {s : ℝ}
    (h : (p s).proj.2 ∈ cover i ∩ cover j) :
    c.linePath base hb j p s =
      determinantCharacter V (c.atlas.transition i j (p s).proj) * c.linePath base hb i p s := by
  rw [linePath, linePath, ← map_mul]
  apply congrArg (determinantCharacter V)
  let x := (p s).proj
  let k := (show pinC V from (p s).snd)
  change c.atlas.transition (base x.2) j x * k =
    c.atlas.transition i j x * (c.atlas.transition (base x.2) i x * k)
  rw [← mul_assoc, c.atlas.transition_comp (base x.2) i j x (hb _) h.1 h.2]

theorem horizontal_overlap (i j : ChartIndex) {p : ℝ → (collarCore).TotalSpace} {s : ℝ}
    (h : (p s).proj.2 ∈ cover i ∩ cover j) (hp : ContinuousAt (fun r => (p r).proj) s)
    (hi : DifferentiableAt ℝ (c.basePath base hb i p) s)
    (hj : DifferentiableAt ℝ (c.basePath base hb j p) s) :
    c.horizontal base hb i p s ↔ c.horizontal base hb j p s := by
  let g (r : ℝ) := determinantCharacter V (c.atlas.transition i j (p r).proj)
  have hg := c.overlap i j (fun r => (p r).proj) s _ _ h hp hi.hasDerivAt hj.hasDerivAt
  have he : c.linePath base hb j p =ᶠ[𝓝 s] (fun r => g r * c.linePath base hb i p r) := by
    filter_upwards [hp.snd.preimage_mem_nhds (((c.isOpen i).inter (c.isOpen j)).mem_nhds h)]
      with r hr
    exact c.linePath_change base hb i j hr
  exact ((horizontalAt_congr (A := c.connectionForm j) (p := c.basePath base hb j p)
    EventuallyEq.rfl he).trans (horizontal_change (A := c.connectionForm i) (B := c.connectionForm j)
      (p := c.basePath base hb i p) (q := c.basePath base hb j p) (g := g) hg)).symm

end Wormholes.PinPlus.PinC.Tube
