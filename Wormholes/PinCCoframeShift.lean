module

public import Wormholes.PinCCoframeEquiv
public import Wormholes.PinCTimeTranslationConnection

/-!
# Time translations in the original time-dependent coframes

Conjugate the partial translations by the normalized bundle map.
Coordinates of tangent vectors in a transported frame are unchanged,
even when the local frame itself depends on time. The determinant
line still obeys the horizontal transport equation in the original chart.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Set

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] {b : ℝ} {cover : ChartIndex → Set M}
  (coframes : TimeDependentCoframes V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "fixedCore" => coframes.fixed.core base hb
local notation "normalization" => coframes.normalize base hb
local notation "σ" => coframes.fixed.shift base hb

/-- The local translation by a real time increment, in time-dependent coframes. -/
def shift (a : ℝ) : OpenPartialHomeomorph (collarCore).TotalSpace (collarCore).TotalSpace :=
  ((normalization).transOpenPartialHomeomorph (σ a)).transHomeomorph (normalization).symm

local notation "τ" => coframes.shift base hb

theorem shift_apply (a : ℝ) (p : (collarCore).TotalSpace) :
    τ a p = (normalization).symm (σ a (normalization p)) := rfl

theorem normalize_shift (a : ℝ) (p : (collarCore).TotalSpace) :
    normalization (τ a p) = σ a (normalization p) := (normalization).apply_symm_apply _

theorem shift_source (a : ℝ) (p : (collarCore).TotalSpace) :
    p ∈ (τ a).source ↔ p.proj.1.val + a ∈ Ioo (-b) b := Iff.rfl

theorem shift_target (a : ℝ) (p : (collarCore).TotalSpace) :
    p ∈ (τ a).target ↔ p.proj.1.val + (-a) ∈ Ioo (-b) b := Iff.rfl

theorem shift_symm (a : ℝ) : (τ a).symm = τ (-a) := by
  apply OpenPartialHomeomorph.ext
  · exact fun _ => rfl
  · intro p
    change τ a p = τ (- -a) p
    rw [neg_neg]
  · rfl

theorem shift_time (a : ℝ) (p : (collarCore).TotalSpace) (hp : p ∈ (τ a).source) :
    (τ a p).proj.1.val = p.proj.1.val + a :=
  coframes.fixed.shift_time base hb a (normalization p) hp

theorem shift_space (a : ℝ) (p : (collarCore).TotalSpace) : (τ a p).proj.2 = p.proj.2 := rfl

theorem shift_act (a : ℝ) (p : (collarCore).TotalSpace) (g : pinC V) :
    τ a (coframes.act base hb p g) = coframes.act base hb (τ a p) g := by
  apply (normalization).injective
  rw [normalize_shift, normalize_act, Tube.shift_act, normalize_act, normalize_shift]

theorem shift_act_source (a : ℝ) (p : (collarCore).TotalSpace) (g : pinC V) :
    coframes.act base hb p g ∈ (τ a).source ↔ p ∈ (τ a).source := Iff.rfl

theorem shift_zero_apply (p : (collarCore).TotalSpace) : τ 0 p = p := by
  apply (normalization).injective
  rw [normalize_shift, Tube.shift_zero_apply]

theorem shift_zero : τ 0 = OpenPartialHomeomorph.refl (collarCore).TotalSpace := by
  apply OpenPartialHomeomorph.ext
  · exact coframes.shift_zero_apply base hb
  · rw [shift_symm, neg_zero]
    exact coframes.shift_zero_apply base hb
  · exact eq_univ_of_forall fun p => (coframes.shift_source base hb 0 p).mpr
      (by rw [add_zero]; exact p.proj.1.property)

theorem shift_add_source (a d : ℝ) (p : (collarCore).TotalSpace) (ha : p ∈ (τ a).source) :
    τ a p ∈ (τ d).source ↔ p ∈ (τ (a + d)).source := by
  rw [shift_source, shift_source, shift_time _ _ _ _ _ ha, add_assoc]

theorem shift_add (a d : ℝ) (p : (collarCore).TotalSpace) (ha : p ∈ (τ a).source)
    (hd : τ a p ∈ (τ d).source) : τ d (τ a p) = τ (a + d) p := by
  apply (normalization).injective
  rw [normalize_shift, normalize_shift, normalize_shift]
  exact coframes.fixed.shift_add base hb a d (normalization p) ha hd

theorem shift_coordinates (i : ChartIndex) (a : ℝ) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i)
    (v : ℝ × VectorSpace) :
    coframes.coordinates base hb i (τ a p) v = coframes.coordinates base hb i p v := by
  have he := coframes.normalize_frame base hb i (τ a p) hp v
  rw [normalize_shift, coframes.fixed.shift_frame base hb i a (normalization p) hp, shift_space] at he
  exact (frame V (((fixedCore).localTriv i (normalization p)).2)).injective
    (he.trans (coframes.normalize_frame base hb i p hp v).symm)

theorem shift_metric (i : ChartIndex) (a : ℝ) (p : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (hs : p ∈ (τ a).source) (u v : ℝ × VectorSpace) :
    (coframes.metric i).spacetimeMetric (p.proj.1.val + a) (τ a p).proj.2 u v =
      (coframes.metric i).spacetimeMetric p.proj.1.val p.proj.2 u v :=
  coframes.fixed.shift_metric base hb i (coframes.metric i) a (normalization p) hp hs u v

theorem shift_vertical_velocity (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i)
    {a : ℝ} (ha : p ∈ (τ a).source) :
    HasDerivAt (fun s => (determinantCharacter V (((collarCore).localTriv i (τ s p)).2) : ℂ))
      (-(coframes.connectionForm i (p.proj.1.val + a,coframes.chart i p.proj.2) (1,0) : ℂ) *
        Complex.I * (determinantCharacter V (((collarCore).localTriv i (τ a p)).2) : ℂ)) a := by
  have he (s : ℝ) : determinantCharacter V (((collarCore).localTriv i (τ s p)).2) =
      determinantCharacter V (((fixedCore).localTriv i (σ s (normalization p))).2) := by
    rw [← normalize_shift, coframes.normalize_line base hb i (τ s p) hp]
  simp only [he]
  exact coframes.fixed.shift_vertical_velocity base hb i (normalization p) hp ha

end Wormholes.PinPlus.PinC.TimeDependentCoframes
