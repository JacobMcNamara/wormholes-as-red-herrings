module

public import Wormholes.PinCTimeLift
public import Wormholes.PinPlusAtlasTime
public import Wormholes.GermTemporalTransport
public import Wormholes.GermGaugeInfinitesimal

/-!
# The connection on the complex determinant line of a Pinᶜ bundle

Use spatial frames fixed in the time coordinate. The Pinᶜ transition
functions can depend on time. For the connection d + i A the transition
law for A is imposed in every direction, using the charts on both
sides of each overlap. The complex determinant line has transition function
z² for a Pinᶜ transition [p,z] (`determinantCharacter_mk`).
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

abbrev Times (b : ℝ) := ↥(Set.Ioo (-b) b)

def zeroTime (hb : 0 < b) : Times b := ⟨0, neg_lt_zero.mpr hb, hb⟩

def realTime (hb : 0 < b) (s : ℝ) : Times b :=
  if hs : s ∈ Set.Ioo (-b) b then ⟨s,hs⟩ else zeroTime hb

theorem realTime_val (hb : 0 < b) (s : Times b) : realTime hb s = s := by
  rw [realTime, dite_eq_left s.property]

theorem realTime_deriv (hb : 0 < b) {s : ℝ} (hs : s ∈ Ioo (-b) b) :
    HasDerivAt (fun t => (realTime hb t).val) 1 s := by
  apply (hasDerivAt_id' s).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [realTime, dite_eq_left ht]

abbrev tubeSets (cover : ChartIndex → Set M) (b : ℝ) (i : ChartIndex) :=
  (Prod.snd : Times b × M → M) ⁻¹' cover i

def inChart (e : OpenPartialHomeomorph M VectorSpace) (p : Times b × M) : ℝ × VectorSpace :=
  (p.1.val, e p.2)

/-- The transition law is the one for the complex determinant line. For a
section written as zⱼ = gᵢⱼ zᵢ this reads dg = i (Aᵢ - Aⱼ) g. -/
structure Tube (V VectorSpace : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] [FiniteDimensional ℝ V] [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
    (cover : ChartIndex → Set M) (b : ℝ) where
  width : 0 < b
  chart : ChartIndex → OpenPartialHomeomorph M VectorSpace
  source : ∀ i, (chart i).source = cover i
  atlas : Cocycle (tubeSets cover b) (pinC V)
  cont : ∀ i j, ContinuousOn (atlas.transition i j) (tubeSets cover b i ∩ tubeSets cover b j)
  frame_fixed : ∀ i j x, x ∈ cover i ∩ cover j → ∀ t : Times b,
    frame V (atlas.transition i j (t,x)) =
      frame V (atlas.transition i j (zeroTime width,x))
  connectionForm : ChartIndex → ℝ × VectorSpace → (ℝ × VectorSpace) →L[ℝ] ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (connectionForm i) (Ioo (-b) b ×ˢ (chart i).target)
  overlap : ∀ i j (p : ℝ → Times b × M) (s : ℝ) (u v : ℝ × VectorSpace),
    (p s).2 ∈ cover i ∩ cover j → ContinuousAt p s →
    HasDerivAt (inChart (chart i) ∘ p) u s →
    HasDerivAt (inChart (chart j) ∘ p) v s →
    HasDerivAt (fun r => (determinantCharacter V (atlas.transition i j (p r)) : ℂ))
      (↑(connectionForm i (inChart (chart i) (p s)) u - connectionForm j (inChart (chart j) (p s)) v) *
        Complex.I * (determinantCharacter V (atlas.transition i j (p s)) : ℂ)) s

namespace Tube

variable (c : Tube V VectorSpace cover b)

include c in
theorem isOpen (i : ChartIndex) : IsOpen (cover i) := (c.source i) ▸ (c.chart i).open_source

theorem chart_mem (i : ChartIndex) {x : M} (h : x ∈ cover i) : c.chart i x ∈ (c.chart i).target :=
  (c.chart i).map_source ((c.source i).symm ▸ h)

theorem inChart_mem (i : ChartIndex) {p : Times b × M} (hp : p.2 ∈ cover i) :
    inChart (c.chart i) p ∈ Ioo (-b) b ×ˢ (c.chart i).target :=
  ⟨p.1.property,c.chart_mem i hp⟩

theorem inChart_continuous (i : ChartIndex) :
    ContinuousOn (inChart (c.chart i) (b := b)) (tubeSets cover b i) :=
  (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
    ((c.chart i).continuousOn.comp continuous_snd.continuousOn
      (fun _ h => (c.source i).symm ▸ (show _ ∈ cover i from h)))

def angle (i : ChartIndex) (p : Times b × M) : ℝ :=
  temporalPrimitive (c.connectionForm i) (inChart (c.chart i) p)

theorem angle_start (i : ChartIndex) (x : M) : c.angle i (zeroTime c.width,x) = 0 :=
  temporalPrimitive_zero _ _

theorem angle_continuous (i : ChartIndex) : ContinuousOn (c.angle i) (tubeSets cover b i) :=
  (temporalPrimitive_smooth (c.chart i).open_target (c.smooth i)).continuousOn.comp
    (c.inChart_continuous i) (fun _ hp => c.inChart_mem i hp)

end Tube

end Wormholes.PinPlus.PinC
