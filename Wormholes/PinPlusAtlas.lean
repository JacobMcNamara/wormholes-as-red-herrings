module

public import Wormholes.PinPlusCocycle
public import Wormholes.PinPlusSmoothLift

/-!
# Smooth Pin and stabilized Spin transition functions

Fix a cocycle of orthonormal frame changes on a manifold cover. The
two types of compatible lifts are equivalent for each fixed auxiliary
unit vector. Only the values on actual overlaps enter the data.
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

@[ext] structure PinAtlas (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)) where
  lifts : Cocycle cover (pinPlus V)
  projects : ∀ i j x (h : x ∈ cover i ∩ cover j), pinProjection V (lifts.get i j x h) = cocycle.get i j x h
  smooth : ∀ i j, ScalarSmoothOn smoothModel (fun x => (lifts.transition i j x).val) (cover i ∩ cover j)

@[ext] structure SpinAtlas (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V))
    (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  lifts : Cocycle cover (spinGroup (form (Stabilized V L)))
  projects : ∀ i j x (h : x ∈ cover i ∩ cover j),
    coversBlock (cocycle.get i j x h) (lifts.get i j x h)
  smooth : ∀ i j, ScalarSmoothOn smoothModel (fun x => (lifts.transition i j x).val) (cover i ∩ cover j)

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

local notation "ψ" => pinToSpin V unitVector hd
local notation "r" => recoverPin unitVector hd hL

def PinAtlas.toSpin (pinAtlas : PinAtlas smoothModel cocycle) : SpinAtlas smoothModel cocycle L where
  lifts := pinAtlas.lifts.map ψ
  projects i j x h := by
    rw [← pinAtlas.projects i j x h]
    exact coversBlock_pin unitVector hd hL _
  smooth i j := by
    simp only [Cocycle.transition_map]
    exact (pinToSpin_smooth_iff unitVector hd _).mpr (pinAtlas.smooth i j)

variable [Nontrivial V]

def SpinAtlas.recover (spinAtlas : SpinAtlas smoothModel cocycle L) : Cocycle cover (pinPlus V) where
  get i j x h := r (spinAtlas.projects i j x h)
  self i x hx := by
    apply pinToSpin_injective unitVector hd
    rw [(recoverPin_spec unitVector hd hL _).2, spinAtlas.lifts.self i x hx, map_one]
  comp i j k x hi hj hk :=
    recoverPin_triple unitVector hd hL _ _ _ (spinAtlas.lifts.comp i j k x hi hj hk)

theorem SpinAtlas.recover_map (spinAtlas : SpinAtlas smoothModel cocycle L) :
    (spinAtlas.recover unitVector hd hL).map ψ = spinAtlas.lifts := by
  apply Cocycle.ext
  funext i j x h
  exact (recoverPin_spec unitVector hd hL (spinAtlas.projects i j x h)).2

theorem SpinAtlas.recover_transition (spinAtlas : SpinAtlas smoothModel cocycle L) (i j : ChartIndex) (x : M) :
    ψ ((spinAtlas.recover unitVector hd hL).transition i j x) = spinAtlas.lifts.transition i j x := by
  rw [← Cocycle.transition_map, spinAtlas.recover_map]

def SpinAtlas.toPin (spinAtlas : SpinAtlas smoothModel cocycle L) : PinAtlas smoothModel cocycle where
  lifts := spinAtlas.recover unitVector hd hL
  projects i j x h := (recoverPin_spec unitVector hd hL (spinAtlas.projects i j x h)).1
  smooth i j := recoverPin_smooth_on unitVector hd
    (fun x _ => spinAtlas.recover_transition unitVector hd hL i j x) (spinAtlas.smooth i j)

theorem PinAtlas.toSpin_toPin (pinAtlas : PinAtlas smoothModel cocycle) :
    (pinAtlas.toSpin unitVector hd hL).toPin unitVector hd hL = pinAtlas := by
  apply PinAtlas.ext
  apply Cocycle.ext
  funext i j x h
  apply pinToSpin_injective unitVector hd
  exact (recoverPin_spec unitVector hd hL ((pinAtlas.toSpin unitVector hd hL).projects i j x h)).2

theorem SpinAtlas.toPin_toSpin (spinAtlas : SpinAtlas smoothModel cocycle L) :
    (spinAtlas.toPin unitVector hd hL).toSpin unitVector hd hL = spinAtlas :=
  SpinAtlas.ext (spinAtlas.recover_map unitVector hd hL)

def atlasEquiv (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)) :
    PinAtlas smoothModel cocycle ≃ SpinAtlas smoothModel cocycle L where
  toFun := PinAtlas.toSpin unitVector hd hL
  invFun := SpinAtlas.toPin unitVector hd hL
  left_inv := PinAtlas.toSpin_toPin unitVector hd hL
  right_inv := SpinAtlas.toPin_toSpin unitVector hd hL

end Wormholes.PinPlus
