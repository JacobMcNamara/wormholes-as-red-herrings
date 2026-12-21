module

public import Wormholes.PinPlusSpinBundleRho

/-!
# The unit normal with its determinant sign

Pairing the orientation with a fixed unit of the determinant line
multiplies the normal by the sign of the local orientation. A change
of chart therefore acts by the orthogonal map times its determinant.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

def signedCoord (i : ChartIndex) (x : M) : V :=
  inner ℝ unitVector (unitDet.coord i x) • unitNormal.coord i x

include hd hL in
theorem signedCoord_unit (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    ‖signedCoord unitVector unitDet unitNormal i x‖ = 1 := by
  have hd0 : unitVector ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' unitVector hd0).mp hL (unitDet.coord i x)
  have hu := unitDet.unit i x hx
  rw [← hr, norm_smul, hd, mul_one] at hu
  rw [signedCoord, ← hr, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hd, one_pow, mul_one, norm_smul, hu, unitNormal.unit i x hx, one_mul]

theorem continuousOn_signedCoord (i : ChartIndex) : ContinuousOn (signedCoord unitVector unitDet unitNormal i)
    (cover i) :=
  (continuousOn_const.inner (unitDet.smooth i).continuousOn).smul (unitNormal.smooth i).continuousOn

theorem signedCoord_change (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    signedCoord unitVector unitDet unitNormal j x =
      LinearMap.det (cocycle.transition i j x).toLinearMap •
        cocycle.transition i j x (signedCoord unitVector unitDet unitNormal i x) := by
  rw [signedCoord, signedCoord, ← unitDet.change i j x hx, real_inner_smul_right,
    map_smul, unitNormal.change i j x hx, mul_smul]

theorem signedCoord_opposite_det (i : ChartIndex) (x : M) :
    signedCoord unitVector unitDet.opposite unitNormal i x = -signedCoord unitVector unitDet unitNormal i x := by
  simp only [signedCoord, UnitDetSection.opposite, inner_neg_right, neg_smul]

theorem signedCoord_opposite_normal (i : ChartIndex) (x : M) :
    signedCoord unitVector unitDet unitNormal.opposite i x = -signedCoord unitVector unitDet unitNormal i x :=
  smul_neg _ _

include hd in
theorem signedCoord_pos (i : ChartIndex) (x : M) (heq : unitDet.coord i x = unitVector) :
    signedCoord unitVector unitDet unitNormal i x = unitNormal.coord i x := by
  rw [signedCoord, heq, real_inner_self_eq_norm_sq, hd, one_pow, one_smul]

include hd in
theorem signedCoord_neg (i : ChartIndex) (x : M) (heq : unitDet.coord i x = -unitVector) :
    signedCoord unitVector unitDet unitNormal i x = -unitNormal.coord i x := by
  rw [signedCoord, heq, inner_neg_right, real_inner_self_eq_norm_sq, hd, one_pow, neg_one_smul]

end Wormholes.PinPlus
