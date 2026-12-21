module

public import Wormholes.PinCCoframeGauge
public import Wormholes.PinCStripWidth

/-!
# Restricting a collar with time-dependent coframes to a narrower strip and finer spatial charts

The coframes, metric and line potentials are unchanged in the finer
charts. The extended transition functions need only agree on their
new overlap. Openness of the finer domains ensures that their derivatives
along any continuous base curve there agree as well.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter Set
open scoped Topology ContDiff
open Wormholes.Spatial.Germ.Cylinder

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M} (coframes : TimeDependentCoframes V VectorSpace cover b)
  {a : ℝ} (ha : 0 < a) (h : a ≤ b) {K : Type*} (j : K → ChartIndex)
  {W : K → Set M} (ho : ∀ i, IsOpen (W i)) (hw : ∀ i, W i ⊆ cover (j i))

def restrictMetric (i : K) : StaticMetric (W i) a VectorSpace where
  spacetimeMetric := (coframes.metric (j i)).spacetimeMetric
  width := ha
  symmetric x hx := (coframes.metric (j i)).symmetric x (hw i hx)
  positive x hx := (coframes.metric (j i)).positive x (hw i hx)
  reflection x hx := (coframes.metric (j i)).reflection x (hw i hx)
  timeDeriv_zero x hx u v t ht :=
    (coframes.metric (j i)).timeDeriv_zero x (hw i hx) u v t (Ioo_subset_Ioo (neg_le_neg h) h ht)

def restrictAtlas : Cocycle (tubeSets W a) (pinC V) where
  get i k p _ := coframes.atlas.transition (j i) (j k) (widen h p.1,p.2)
  self i p hp := coframes.atlas.transition_self (j i) (widen h p.1,p.2) (hw i hp)
  comp i k l p hi hk hl := coframes.atlas.transition_comp (j i) (j k) (j l) (widen h p.1,p.2)
    (hw i hi) (hw k hk) (hw l hl)

theorem restrictAtlas_transition (i k : K) (p : Times a × M) (hp : p.2 ∈ W i ∩ W k) :
    (coframes.restrictAtlas h j hw).transition i k p =
      coframes.atlas.transition (j i) (j k) (widen h p.1,p.2) :=
  (coframes.restrictAtlas h j hw).transition_eq i k p hp

theorem restrictAtlas_continuous (i k : K) :
    ContinuousOn ((coframes.restrictAtlas h j hw).transition i k) (tubeSets W a i ∩ tubeSets W a k) := by
  have hm : MapsTo (fun p : Times a × M => (widen h p.1,p.2))
      (tubeSets W a i ∩ tubeSets W a k) (tubeSets cover b (j i) ∩ tubeSets cover b (j k)) :=
    fun _ hp => ⟨hw i hp.1, hw k hp.2⟩
  exact ((coframes.cont (j i) (j k)).comp
    (((continuous_widen h).comp continuous_fst).prodMk continuous_snd).continuousOn hm).congr
      (coframes.restrictAtlas_transition h j hw i k)

def restrict : TimeDependentCoframes V VectorSpace W a where
  width := ha
  chart i := (coframes.chart (j i)).restrOpen (W i) (ho i)
  source i := by
    rw [OpenPartialHomeomorph.restrOpen_source, coframes.source, inter_eq_right.mpr (hw i)]
  atlas := coframes.restrictAtlas h j hw
  cont := coframes.restrictAtlas_continuous h j hw
  metric := coframes.restrictMetric ha h j hw
  coframeAt i p := coframes.coframeAt (j i) (widen h p.1,p.2)
  coframe i u := (coframes.coframe (j i) u).comp
    (((continuous_widen h).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => hw i hp)
  isometry i p hp := coframes.isometry (j i) (widen h p.1,p.2) (hw i hp)
  spatial_change i k x hx :=
    coframes.spatial_change (j i) (j k) x ⟨hw i hx.1, hw k hx.2⟩
  frame_change i k p hp r v := by
    rw [coframes.restrictAtlas_transition h j hw i k p hp]
    exact coframes.frame_change (j i) (j k) (widen h p.1,p.2) ⟨hw i hp.1, hw k hp.2⟩ r v
  connectionForm i := coframes.connectionForm (j i)
  smooth i := (coframes.smooth (j i)).mono
    (fun _ hp => ⟨Ioo_subset_Ioo (neg_le_neg h) h hp.1, hp.2.1⟩)
  overlap i k p s u v hp hc hi hk := by
    let q (r : ℝ) := (widen h (p r).1,(p r).2)
    have hq : ContinuousAt q s :=
      ((continuous_widen h).continuousAt.comp hc.fst).prodMk_nhds hc.snd
    have hd := coframes.overlap (j i) (j k) q s u v ⟨hw i hp.1, hw k hp.2⟩ hq hi hk
    rw [coframes.restrictAtlas_transition h j hw i k (p s) hp]
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc.snd.preimage_mem_nhds (((ho i).inter (ho k)).mem_nhds hp)] with r hr
    rw [coframes.restrictAtlas_transition h j hw i k (p r) hr]

local notation "restrictedCoframes" => coframes.restrict ha h j ho hw

theorem restrict_transition (i k : K) (p : Times a × M) (hp : p.2 ∈ W i ∩ W k) :
    (restrictedCoframes).atlas.transition i k p = coframes.atlas.transition (j i) (j k) (widen h p.1,p.2) :=
  coframes.restrictAtlas_transition h j hw i k p hp

theorem restrict_chart (i : K) :
    (restrictedCoframes).chart i = (coframes.chart (j i)).restrOpen (W i) (ho i) := rfl

theorem restrict_coframes (i : K) (p : Times a × M) :
    (restrictedCoframes).coframeAt i p = coframes.coframeAt (j i) (widen h p.1,p.2) := rfl

theorem restrict_A (i : K) : (restrictedCoframes).connectionForm i = coframes.connectionForm (j i) := rfl

theorem restrict_metric (i : K) : ((restrictedCoframes).metric i).spacetimeMetric = (coframes.metric (j i)).spacetimeMetric := rfl

theorem restrict_symmetric (hs : coframes.Symmetric) : (restrictedCoframes).Symmetric := by
  intro i
  constructor
  · intro p hp
    exact (hs (j i)).translation p ⟨Ioo_subset_Ioo (neg_le_neg h) h hp.1, hp.2.1⟩
  · intro x hx
    exact (hs (j i)).reflection x hx.1

end Wormholes.PinPlus.PinC.TimeDependentCoframes
