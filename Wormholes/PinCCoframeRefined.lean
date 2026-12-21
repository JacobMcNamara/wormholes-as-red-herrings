module

public import Wormholes.PinCStripDetect
public import Wormholes.PinCStripRefinement

/-!
# Reflection and the central sign under simultaneous refinements

Shrink the time interval, refine the spatial chart domains, and pick
an arbitrary chart at each point of the new cover. The induced ambient
germ intertwines the reflections and deck maps of the two descriptions.
The uniqueness test identifies even independently constructed lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter
open scoped Topology

open Set

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M} (coframes : TimeDependentCoframes V VectorSpace cover b)
  {a : ℝ} (ha : 0 < a) (h : a ≤ b) {K : Type*} (j : K → ChartIndex)
  {W : K → Set M} (ho : ∀ i, IsOpen (W i)) (hw : ∀ i, W i ⊆ cover (j i))

local notation "restrictedCoframes" => coframes.restrict ha h j ho hw

local notation "refinement" => coframes.refinement ha h j ho hw

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (fine : M → K) (hf : ∀ x, x ∈ W (fine x))
  {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ A H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

local notation "o₀" => coframes.restrictOrientation ha h j ho hw unitDet
local notation "n₀" => coframes.restrictNormal ha h j ho hw unitNormal
local notation "mapOfGerms" => StripMap.germ (refinement) fine hf base hb IsHomeomorph.id
local notation "ρ" => coframes.reflectGerm base hb unitVector he hL unitDet unitNormal
local notation "ρ₀" => reflectGerm (restrictedCoframes) fine hf unitVector he hL (o₀) (n₀)
local notation "P" => StripMap.onStrip (refinement) fine hf base hb
local notation "T" => core (restrictedCoframes) fine hf


theorem refined_reflectGerm : (ρ₀).trans (mapOfGerms) = (mapOfGerms).trans (ρ) :=
  (refinement).germ_reflect fine hf base hb IsHomeomorph.id unitVector he hL (o₀) (n₀) unitDet unitNormal
    (coframes.refinement_orientation ha h j ho hw unitDet) (coframes.refinement_normal ha h j ho hw unitNormal)

theorem refined_deckGerm :
    ((restrictedCoframes).deckGerm fine hf).trans (mapOfGerms) = (mapOfGerms).trans (coframes.deckGerm base hb) :=
  (refinement).germ_deck fine hf base hb IsHomeomorph.id

include he hL in
theorem refined_lifts (hs : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    {F : (T).TotalSpace → (T).TotalSpace}
    {F' : (coframes.core base hb).TotalSpace → (coframes.core base hb).TotalSpace}
    (hF : (restrictedCoframes).IsReflection fine hf unitVector (o₀) (n₀) F)
    (hF' : coframes.IsReflection base hb unitVector unitDet unitNormal F') (p : (T).TotalSpace) :
    P (F p) = F' (P p) := by
  rw [(restrictedCoframes).reflect_unique fine hf unitVector he hL (o₀) (n₀) (coframes.restrict_symmetric ha h j ho hw hs)
      (coframes.restrict_timeNormal ha h j ho hw unitNormal hn) hF,
    coframes.reflect_unique base hb unitVector he hL unitDet unitNormal hs hn hF']
  exact (refinement).onStrip_reflect fine hf base hb unitVector he hL (o₀) (n₀) unitDet unitNormal
    (coframes.refinement_orientation ha h j ho hw unitDet) (coframes.refinement_normal ha h j ho hw unitNormal) p

theorem refined_shift (s : ℝ) (p : (T).TotalSpace) (hp : p ∈ ((restrictedCoframes).shift fine hf s).source) :
    P ((restrictedCoframes).shift fine hf s p) = coframes.shift base hb s (P p) :=
  (refinement).onStrip_shift fine hf base hb s p hp

end Wormholes.PinPlus.PinC.TimeDependentCoframes
