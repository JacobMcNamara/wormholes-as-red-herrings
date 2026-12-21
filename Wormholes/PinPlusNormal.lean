module

public import Wormholes.PinPlusPrincipalCover

/-!
# A cooriented unit normal in Pin⁺ frame coordinates

The coordinates of the normal in a frame are independent of the local
chart used to compute them. The choice of a chart containing each base
point need not vary continuously.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


structure UnitNormal (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (cocycle :
    Cocycle cover (V ≃ₗᵢ[ℝ] V)) where
  coord : ChartIndex → M → V
  unit : ∀ i x, x ∈ cover i → ‖coord i x‖ = 1
  smooth : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (coord i) (cover i)
  change : ∀ i j x, x ∈ cover i ∩ cover j → cocycle.transition i j x (coord i x) = coord j x

def UnitNormal.opposite (unitNormal : UnitNormal smoothModel cocycle) : UnitNormal smoothModel cocycle where
  coord i x := -unitNormal.coord i x
  unit i x hx := (norm_neg _).trans (unitNormal.unit i x hx)
  smooth i := contDiff_neg.contMDiff.comp_contMDiffOn (unitNormal.smooth i)
  change i j x hx := by rw [map_neg, unitNormal.change i j x hx]

omit [FiniteDimensional ℝ V] in
theorem UnitNormal.opposite_twice (unitNormal : UnitNormal smoothModel cocycle) :
    unitNormal.opposite.opposite = unitNormal := by
  simp [UnitNormal.opposite]

namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))
  (unitNormal : UnitNormal smoothModel cocycle)

local notation "pinCore" => pinAtlas.pinCore ho base hb

def frameNormal (p : (pinCore).TotalSpace) : V :=
  (π₊ (show pinPlus V from p.snd)).symm (unitNormal.coord (base p.proj) p.proj)

local notation "N" => pinAtlas.frameNormal ho base hb unitNormal

theorem frameNormal_unit (p : (pinCore).TotalSpace) : ‖N p‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (unitNormal.unit _ _ (hb _))

theorem frameNormal_local (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    N p = (π₊ ((pinCore).localTriv i p).2).symm (unitNormal.coord i p.proj) := by
  change _ = (π₊ (pinAtlas.lifts.transition (base p.proj) i p.proj * (show pinPlus V from p.snd))).symm _
  rw [map_mul, projection_transition]
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  change cocycle.transition (base p.proj) i p.proj
    (π₊ (show pinPlus V from p.snd) (N p)) = unitNormal.coord i p.proj
  rw [frameNormal, LinearIsometryEquiv.apply_symm_apply]
  exact unitNormal.change _ _ _ ⟨hb p.proj, hi⟩

theorem continuous_frameNormal : Continuous (N) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let i := base p.proj
  have h := (FiberBundle.continuousAt_totalSpace (pinPlus V)
    (id : (pinCore).TotalSpace → (pinCore).TotalSpace) (x₀ := p)).mp continuousAt_id
  have h₁ : ContinuousAt (fun q : (pinCore).TotalSpace => q.proj) p := h.1
  have h₂ : ContinuousAt (fun q : (pinCore).TotalSpace => ((pinCore).localTriv i q).2) p := h.2
  have hu := (ho i).mem_nhds (show p.proj ∈ cover i from hb p.proj)
  have hn := ((unitNormal.smooth i).continuousOn.continuousAt hu).comp h₁
  have hc : Continuous (fun g : pinPlus V => (π₊ g).symm.toLinearIsometry.toContinuousLinearMap) := by
    have hπ : Continuous (fun f : V ≃ₗᵢ[ℝ] V => f.toLinearIsometry.toContinuousLinearMap) :=
      continuous_induced_dom
    have hv := hπ.comp (pinProjection_continuous.comp (continuous_inv (G := pinPlus V)))
    simp only [Function.comp_def, map_inv] at hv
    exact hv
  refine ((hc.continuousAt.comp h₂).clm_apply hn).congr_of_eventuallyEq ?_
  filter_upwards [h₁.preimage_mem_nhds hu] with q hq
  exact pinAtlas.frameNormal_local ho base hb unitNormal i q hq

end PinAtlas

end Wormholes.PinPlus
