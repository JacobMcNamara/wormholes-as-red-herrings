module

public import Wormholes.PinCCoframeGauge

/-!
# The normalized gauge on the bundle with time-dependent coframes

The total-space equivalence covers the identity and commutes with
the principal action. It fixes the central slice and leaves the line
coordinate unchanged, even away from time zero.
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

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))


abbrev core := coframes.atlas.tubeCore coframes.isOpen base hb coframes.cont
abbrev act := coframes.atlas.tubeAct coframes.isOpen base hb coframes.cont

local notation "collarCore" => coframes.core base hb
local notation "fixedCore" => coframes.fixed.core base hb
local notation "coframeAction" => coframes.act base hb
local notation "D'" => coframes.fixed.act base hb

def normalize : (collarCore).TotalSpace ≃ₜ (fixedCore).TotalSpace :=
  coframes.atlas.gaugeEquiv coframes.fixedAtlas (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont coframes.fixed_continuous coframes.gauge
      coframes.continuous_gauge
      (coframes.atlas.changeGauge_intertwine coframes.gauge)

local notation "normalization" => coframes.normalize base hb

theorem normalize_proj (p : (collarCore).TotalSpace) : (normalization p).proj = p.proj := rfl

theorem normalize_symm_proj (p : (fixedCore).TotalSpace) : ((normalization).symm p).proj = p.proj := rfl

theorem normalize_start (x : M) (g : pinC V) :
    normalization ⟨(z₀,x),g⟩ = ⟨(z₀,x),g⟩ := by
  change (⟨(z₀,x),coframes.gauge (base x) (z₀,x) * g⟩ : (fixedCore).TotalSpace) = _
  rw [coframes.gauge_start _ _ (hb x), one_mul]

theorem normalize_act (p : (collarCore).TotalSpace) (g : pinC V) : normalization (coframeAction p g) =
    D' (normalization p) g :=
  coframes.atlas.gaugeEquiv_act coframes.fixedAtlas (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun y => hb y.2) coframes.cont coframes.fixed_continuous coframes.gauge
      coframes.continuous_gauge
      (coframes.atlas.changeGauge_intertwine coframes.gauge) p g

theorem normalize_symm_act (p : (fixedCore).TotalSpace) (g : pinC V) :
    (normalization).symm (D' p g) = coframeAction ((normalization).symm p) g := by
  apply (normalization).injective
  rw [normalize_act, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem normalize_local (i : ChartIndex) (p : (collarCore).TotalSpace) (hx : p.proj.2 ∈ cover i) :
    (fixedCore).localTriv i (normalization p) = (p.proj, coframes.gauge i p.proj * ((collarCore).localTriv
      i p).2) :=
  coframes.atlas.localTriv_gaugeEquiv coframes.fixedAtlas (fun j => (coframes.isOpen j).preimage continuous_snd)
    (base ∘ Prod.snd) (fun y => hb y.2) coframes.cont coframes.fixed_continuous coframes.gauge
      coframes.continuous_gauge
      (coframes.atlas.changeGauge_intertwine coframes.gauge) i p hx

theorem normalize_line (i : ChartIndex) (p : (collarCore).TotalSpace) (hx : p.proj.2 ∈ cover i) :
    determinantCharacter V (((fixedCore).localTriv i (normalization p)).2) = determinantCharacter V
      (((collarCore).localTriv i p).2) := by
  rw [normalize_local coframes base hb i p hx]
  simp only [map_mul, gauge_line, one_mul]

omit [Nontrivial V] [FiniteDimensional ℝ V] in
theorem comp_frame (f g : V ≃ₗᵢ[ℝ] V) (w : V) : (f * g) w = f (g w) := rfl

def coordinates (i : ChartIndex) (p : (collarCore).TotalSpace) (v : ℝ × VectorSpace) : V :=
  (frame V (((collarCore).localTriv i p).2)).symm (coframes.coframeAt i p.proj v)

theorem normalize_frame (i : ChartIndex) (p : (collarCore).TotalSpace) (hx : p.proj.2 ∈ cover i)
    (v : ℝ × VectorSpace) :
    frame V (((fixedCore).localTriv i (normalization p)).2) (coframes.coordinates base hb i p v) =
      coframes.coframeAt i (z₀,p.proj.2) v := by
  rw [normalize_local coframes base hb i p hx]
  simp only [map_mul, coordinates, comp_frame,
    LinearIsometryEquiv.apply_symm_apply, gauge_frame coframes i p.proj hx]

theorem coordinates_change (i j : ChartIndex) (p : (collarCore).TotalSpace) (hx : p.proj.2 ∈ cover i ∩ cover j)
    (r : ℝ) (v : VectorSpace) :
    coframes.coordinates base hb i p (r,v) = coframes.coordinates base hb j p
      (r, fderiv ℝ (coframes.chart j ∘ (coframes.chart i).symm) (coframes.chart i p.proj.2) v) := by
  have he : ((collarCore).localTriv j p).2 = coframes.atlas.transition i j p.proj * ((collarCore).localTriv
    i p).2 := by
    change coframes.atlas.transition (base p.proj.2) j p.proj * (show pinC V from p.snd) =
      coframes.atlas.transition i j p.proj *
        (coframes.atlas.transition (base p.proj.2) i p.proj * (show pinC V from p.snd))
    rw [← mul_assoc, coframes.atlas.transition_comp _ _ _ p.proj (hb _) hx.1 hx.2]
  unfold coordinates
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  rw [he, map_mul, comp_frame, LinearIsometryEquiv.apply_symm_apply,
    coframes.frame_change i j p.proj hx]

end Wormholes.PinPlus.PinC.TimeDependentCoframes
