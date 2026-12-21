module

public import Wormholes.PinPlusFrameBundle
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The orientation sign of an orthonormal frame

The determinant is continuous in the operator topology and takes only
the values +1 and -1 on the orthogonal group.
-/

public section

namespace Wormholes.PinPlus

theorem orthogonal_det_cases {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V ≃ₗᵢ[ℝ] V) :
    LinearMap.det f.toLinearMap = 1 ∨ LinearMap.det f.toLinearMap = -1 := by
  apply (abs_eq zero_le_one).mp
  rw [← LinearMap.normDet_eq_abs_det]
  exact f.toLinearIsometry.normDet_eq_one

theorem continuous_orthogonal_det (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Continuous (fun f : V ≃ₗᵢ[ℝ] V => LinearMap.det f.toLinearMap) := by
  have hc : Continuous (fun f : V ≃ₗᵢ[ℝ] V => f.toLinearIsometry.toContinuousLinearMap) :=
    continuous_induced_dom
  exact ContinuousLinearMap.continuous_det.comp hc

end Wormholes.PinPlus
