module

public import Wormholes.PinPlusNormalInFrameSign
public import Wormholes.PinPlusOverlap

/-!
# The stabilized rotation in frame coordinates

The determinant-line vector in the rotation is transported by the frame.
The lifted reflection is smooth in smoothly parametrized local data.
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

local notation "π₊" => pinProjection V


theorem normalLiftInFrame_val (g : pinPlus V) (n : V) (hn : ‖n‖ = 1) :
    (g * normalLiftInFrame g n hn).val = ι (form V) n * involute g.val := by
  change g.val * ι (form V) ((π₊ g).symm n) = _
  rw [frame_normal, involute_det, mul_smul_comm]

theorem normalLiftInFrame_smoothOn {g : M → pinPlus V} {n : M → V} {r : M → pinPlus V}
    (hg : ScalarSmoothOn smoothModel (fun x => (g x).val) s)
    (hn : ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ n s) (hu : ∀ x ∈ s, ‖n x‖ = 1)
    (hr : ∀ x, ∀ hx : x ∈ s, r x = g x * normalLiftInFrame (g x) (n x) (hu x hx)) :
    ScalarSmoothOn smoothModel (fun x => (r x).val) s := by
  refine (clifford_mul_smooth (((scalarSmoothOn_iff n).mpr hn).linear (ι (form V)))
    (hg.linear involute.toLinearMap)).congr ?_
  intro x hx
  exact (congrArg Subtype.val (hr x hx)).trans (normalLiftInFrame_val _ _ _)

theorem normalLiftInFrame_smooth {g : M → pinPlus V} {n : M → V}
    (hg : ScalarSmoothOn smoothModel (fun x => (g x).val) s)
    (hn : ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ n s) (hu : ∀ x, ‖n x‖ = 1) :
    ScalarSmoothOn smoothModel (fun x => (g x * normalLiftInFrame (g x) (n x) (hu x)).val) s := by
  exact normalLiftInFrame_smoothOn hg hn (fun x _ => hu x) (fun _ _ => rfl)

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
local notation "ψ" => pinToSpin V unitVector hd

include hL in
theorem normalLiftInFrame_rho (g : pinPlus V) (n : V) (hn : ‖n‖ = 1) :
    (ψ (g * normalLiftInFrame g n hn)).val =
      rho n (LinearMap.det (π₊ g).toLinearMap • unitVector) * (ψ g).val := by
  have he := (coversBlock_pin unitVector hd hL g).rho_intertwines ((π₊ g).symm n) unitVector
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  change stabilize V unitVector hd (g.val * ι (form V) ((π₊ g).symm n)) = _
  rw [map_mul, stabilize_ι]
  exact he

open Submodule in
theorem normalLiftInFrame_det (g : pinPlus V) (n : V) (hn : ‖n‖ = 1) :
    LinearMap.det (π₊ (g * normalLiftInFrame g n hn)).toLinearMap =
      -LinearMap.det (π₊ g).toLinearMap := by
  rw [normalLiftInFrame_projection]
  change LinearMap.det ((ℝ ∙ n)ᗮ.reflection.toLinearMap.comp (π₊ g).toLinearMap) = _
  rw [LinearMap.det_comp, hyperplane_det n hn, neg_one_mul]

end Wormholes.PinPlus
