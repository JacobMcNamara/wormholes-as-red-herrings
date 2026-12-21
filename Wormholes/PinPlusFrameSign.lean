module

public import Wormholes.PinPlusOrthogonal
public import Wormholes.PinPlusHyperplane

/-!
# The sign in moving a normal across a change of frame

The Clifford grade involution multiplies a Pin⁺ element by
the determinant of the orthogonal transformation it covers. Hence
transporting an ordinary Clifford vector across the frame change
introduces this determinant.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "i" => ι (form V)
local notation "π₊" => pinProjection V

theorem involute_det (g : pinPlus V) :
    involute g.val = LinearMap.det (π₊ g).toLinearMap • g.val := by
  obtain ⟨g, hg⟩ := g
  unfold pinPlus at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    change involute (1 : CliffordAlgebra (form V)) = LinearMap.det (π₊ 1).toLinearMap • 1
    rw [map_one, map_one]
    change (1 : CliffordAlgebra (form V)) = LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • 1
    rw [LinearMap.det_id, one_smul]
  | mul_left x hx y hy ih =>
    obtain ⟨n, hn, rfl⟩ := hx
    let u : pinPlus V := ⟨y, hy⟩
    let t := reflectionLift n hn
    change involute y = LinearMap.det (π₊ u).toLinearMap • y at ih
    change involute (i n * y) = LinearMap.det (π₊ (t * u)).toLinearMap • (i n * y)
    have hp : LinearMap.det (π₊ t).toLinearMap = -1 := by
      rw [show π₊ t = _ from pinProjection_reflection n hn, hyperplane_det n hn]
    have hm : LinearMap.det (π₊ (t * u)).toLinearMap =
        LinearMap.det (π₊ t).toLinearMap * LinearMap.det (π₊ u).toLinearMap := by
      rw [map_mul]
      exact LinearMap.det_comp (π₊ t).toLinearMap (π₊ u).toLinearMap
    rw [hm, hp, map_mul, involute_ι, ih, neg_mul, mul_smul_comm, neg_one_mul, neg_smul]

theorem frame_normal (g : pinPlus V) (n : V) :
    g.val * i ((π₊ g).symm n) = LinearMap.det (π₊ g).toLinearMap • (i n * g.val) := by
  have h := congrArg (fun x => x * g.val) (pinProjection_action g ((π₊ g).symm n))
  rw [LinearIsometryEquiv.apply_symm_apply, mul_assoc, (pinPlus_reverse g.property).2,
    mul_one] at h
  rw [← h, ← smul_mul_assoc, ← map_smul, ← involute_det, involute_involute]

theorem frame_normal_spin (g : pinPlus V) (n : V) (hg : LinearMap.det (π₊ g).toLinearMap = 1) :
    g.val * i ((π₊ g).symm n) = i n * g.val := by
  rw [frame_normal, hg, one_smul]

end Wormholes.PinPlus
