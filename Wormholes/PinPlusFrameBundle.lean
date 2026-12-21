module

public import Wormholes.PinPlusAtlas
public import Wormholes.PinPlusCovering
public import Wormholes.PinPlusPrincipal

/-!
# The frame bundle and its smooth Pin lifts

The projected cocycle gives the orthonormal frame transitions. The
smooth lifts give a principal bundle because their coordinate functions
are continuous and the gluing maps commute with right multiplication.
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

scoped instance orthogonalContinuousMul : ContinuousMul (V ≃ₗᵢ[ℝ] V) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hc : Continuous (fun f : V ≃ₗᵢ[ℝ] V => f.toLinearIsometry.toContinuousLinearMap) :=
      continuous_induced_dom
    exact (hc.comp continuous_fst).clm_comp (hc.comp continuous_snd)

theorem pin_continuousOn {u : M → pinPlus V}
    (hu : ScalarSmoothOn smoothModel (fun x => (u x).val) s) : ContinuousOn u s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (pinPlus_continuous_iff _).mpr
  exact fun ℓ => continuousOn_iff_continuous_domRestrict.mp (hu ℓ).continuousOn

namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle)

theorem continuous (i j : ChartIndex) : ContinuousOn (pinAtlas.lifts.transition i j) (cover i ∩ cover j) :=
  pin_continuousOn (pinAtlas.smooth i j)

theorem map_projection : pinAtlas.lifts.map π₊ = cocycle := by
  apply Cocycle.ext
  funext i j x h
  exact pinAtlas.projects i j x h

theorem projection_transition (i j : ChartIndex) (x : M) :
    π₊ (pinAtlas.lifts.transition i j x) = cocycle.transition i j x := by
  rw [← Cocycle.transition_map, pinAtlas.map_projection]

include pinAtlas in
theorem frame_continuous (i j : ChartIndex) : ContinuousOn (cocycle.transition i j) (cover i ∩ cover j) :=
  (pinProjection_continuous.comp_continuousOn (pinAtlas.continuous i j)).congr
    fun x _ => (pinAtlas.projection_transition i j x).symm

variable (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

abbrev pinCore : FiberBundleCore ChartIndex M (pinPlus V) :=
  pinAtlas.lifts.core ho base hb pinAtlas.continuous

abbrev frameCore : FiberBundleCore ChartIndex M (V ≃ₗᵢ[ℝ] V) :=
  cocycle.core ho base hb pinAtlas.frame_continuous

end PinAtlas

end Wormholes.PinPlus
