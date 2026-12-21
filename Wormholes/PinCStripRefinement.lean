module

public import Wormholes.PinCStripMap
public import Wormholes.PinCStripRestrict

/-!
# The map of coupled collars induced by a refinement

An inclusion of a narrower strip and finer spatial charts uses the
transition from each original parent chart to the target chart.
The section of the real orientation line and the unit normal restrict
by evaluating their coordinates in the parent charts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Set

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M} (coframes : TimeDependentCoframes V VectorSpace cover b)
  {a : ℝ} (ha : 0 < a) (h : a ≤ b) {K : Type*} (j : K → ChartIndex)
  {W : K → Set M} (ho : ∀ i, IsOpen (W i)) (hw : ∀ i, W i ⊆ cover (j i))

local notation "restrictedCoframes" => coframes.restrict ha h j ho hw

def refinement : StripMap (restrictedCoframes) coframes h id where
  cont := continuous_id
  atlas := {
    change i k p := coframes.atlas.transition (j i) k (widen h p.1,p.2)
    compat i i' k l p hi hi' hk hl := by
      rw [coframes.restrict_transition ha h j ho hw i i' p ⟨hi,hi'⟩]
      exact (coframes.atlas.transition_comp (j i) k l (widen h p.1,p.2) (hw i hi) hk hl).trans
        (coframes.atlas.transition_comp (j i) (j i') l (widen h p.1,p.2)
          (hw i hi) (hw i' hi') hl).symm
  }
  local_cont i k := (coframes.cont (j i) k).comp (continuous_stripBase h continuous_id).continuousOn
    (fun _ hp => ⟨hw i hp.1, hp.2⟩)
  spatial i k x hi hk := coframes.spatial_change (j i) k x ⟨hw i hi,hk⟩
  tangent i k p hi hk := coframes.frame_change (j i) k (widen h p.1,p.2) ⟨hw i hi,hk⟩
  connection i k p s u v hi hk hc hu hv :=
    coframes.overlap (j i) k (stripBase h id ∘ p) s u v ⟨hw i hi,hk⟩
      ((continuous_stripBase h continuous_id).continuousAt.comp hc) hu hv

local notation "refinement" => coframes.refinement ha h j ho hw

theorem refinement_change (i : K) (k : ChartIndex) (p : Times a × M) :
    (refinement).atlas.change i k p = coframes.atlas.transition (j i) k (widen h p.1,p.2) := rfl

theorem refinement_atZero (i : K) (k : ChartIndex) (x : M) (hi : x ∈ W i) (hk : x ∈ cover k) :
    (refinement).atZero.change i k x = coframes.fixed.slice.transition (j i) k x :=
  (coframes.fixed_slice (j i) k x ⟨hw i hi,hk⟩).symm

theorem restrict_slice_transition (i k : K) (x : M) (hx : x ∈ W i ∩ W k) :
    (restrictedCoframes).fixed.slice.transition i k x = coframes.fixed.slice.transition (j i) (j k) x := by
  rw [(restrictedCoframes).fixed_slice i k x hx, coframes.fixed_slice (j i) (j k) x ⟨hw i hx.1,hw k hx.2⟩]
  exact coframes.restrict_transition ha h j ho hw i k (zeroTime ha,x) hx

theorem restrict_slice_frame (i k : K) (x : M) (hx : x ∈ W i ∩ W k) :
    ((restrictedCoframes).fixed.slice.map (frame V)).transition i k x =
      (coframes.fixed.slice.map (frame V)).transition (j i) (j k) x := by
  rw [Cocycle.transition_map, Cocycle.transition_map,
    coframes.restrict_slice_transition ha h j ho hw i k x hx]

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

def restrictOrientation : UnitDetSection smoothModel ((restrictedCoframes).fixed.slice.map (frame V)) DetLine where
  coord i := unitDet.coord (j i)
  unit i x hx := unitDet.unit (j i) x (hw i hx)
  smooth i := (unitDet.smooth (j i)).mono (hw i)
  change i k x hx := by
    rw [coframes.restrict_slice_frame ha h j ho hw i k x hx]
    exact unitDet.change (j i) (j k) x ⟨hw i hx.1,hw k hx.2⟩

def restrictNormal : UnitNormal smoothModel ((restrictedCoframes).fixed.slice.map (frame V)) where
  coord i := unitNormal.coord (j i)
  unit i x hx := unitNormal.unit (j i) x (hw i hx)
  smooth i := (unitNormal.smooth (j i)).mono (hw i)
  change i k x hx := by
    rw [coframes.restrict_slice_frame ha h j ho hw i k x hx]
    exact unitNormal.change (j i) (j k) x ⟨hw i hx.1,hw k hx.2⟩

theorem refinement_orientation (i : K) (k : ChartIndex) (x : M) (hi : x ∈ W i) (hk : x ∈ cover k) :
    LinearMap.det (frame V ((refinement).atZero.change i k x)).toLinearMap •
      (coframes.restrictOrientation ha h j ho hw unitDet).coord i x = unitDet.coord k x := by
  rw [coframes.refinement_atZero ha h j ho hw i k x hi hk, ← Cocycle.transition_map]
  exact unitDet.change (j i) k x ⟨hw i hi,hk⟩

theorem refinement_normal (i : K) (k : ChartIndex) (x : M) (hi : x ∈ W i) (hk : x ∈ cover k) :
    frame V ((refinement).atZero.change i k x) ((coframes.restrictNormal ha h j ho hw unitNormal).coord i x) =
      unitNormal.coord k x := by
  rw [coframes.refinement_atZero ha h j ho hw i k x hi hk, ← Cocycle.transition_map]
  exact unitNormal.change (j i) k x ⟨hw i hi,hk⟩

theorem restrict_timeNormal (hn : coframes.TimeNormal unitNormal) :
    (restrictedCoframes).TimeNormal (coframes.restrictNormal ha h j ho hw unitNormal) :=
  fun i x hi => hn (j i) x (hw i hi)

end Wormholes.PinPlus.PinC.TimeDependentCoframes
