module

public import Wormholes.StabilizedFrameCover
public import Wormholes.SmoothArcTransport

/-!
# Transport in a principal quaternion covering

For a left deck action, the transported frame coordinate is the inverse
of the deck element taking the target lift to the lifted endpoint.
This convention makes a second traversal multiply on the left.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open PinPoint.Stable

/-- A continuous assignment of the two marked axis directions on the cover. -/
structure FrameAxes (E : Type*) [TopologicalSpace E] [MulAction FrameLifts E] where
  axis : E → Bool × Bool
  cont : Continuous axis
  equiv : ∀ q z, axis (q • z) =
    ((project q).1 ^^ (axis z).1, (project q).2 ^^ (axis z).2)

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction FrameLifts E] {π : E → M} (hp : IsQuotientCoveringMap π FrameLifts)
  {x y z : M}

def frameRelabel (r : FrameLifts) (a : π ⁻¹' {x}) : π ⁻¹' {x} :=
  hp.toPermFiber x r a

@[simp] theorem frameRelabel_val (r : FrameLifts) (a : π ⁻¹' {x}) :
    (frameRelabel hp r a).val = r • a.val := rfl

@[simp] theorem frameRelabel_one (a : π ⁻¹' {x}) : frameRelabel hp 1 a = a :=
  Subtype.ext (one_smul _ _)

theorem frameRelabel_mul (r s : FrameLifts) (a : π ⁻¹' {x}) :
    frameRelabel hp (r * s) a = frameRelabel hp r (frameRelabel hp s a) :=
  Subtype.ext (mul_smul _ _ _)

theorem frameRelabel_monodromy (γ : Path x y) (r : FrameLifts) (a : π ⁻¹' {x}) :
    hp.isCoveringMap.monodromy (.mk γ) (frameRelabel hp r a) =
      frameRelabel hp r (hp.isCoveringMap.monodromy (.mk γ) a) :=
  hp.monodromy_toPermFiber (γ := .mk γ) (g := r) (e := a)

/-- Transport of a path relative to the chosen lifts of its endpoints. -/
def frameTransport (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) : FrameLifts :=
  (hp.fiberEquivGroup b (hp.isCoveringMap.monodromy (.mk γ) a))⁻¹

theorem frameTransport_endpoint (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    hp.isCoveringMap.monodromy (.mk γ) a = frameRelabel hp (frameTransport hp γ a b)⁻¹ b := by
  rw [frameTransport, inv_inv]
  exact Subtype.ext (hp.fiberEquivGroup_smul_self b).symm

theorem frameTransport_lift_endpoint (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    hp.isCoveringMap.liftPath γ a.val (γ.source.trans a.property.symm) 1 =
      (frameTransport hp γ a b)⁻¹ • b.val :=
  congrArg Subtype.val (frameTransport_endpoint hp γ a b)

theorem frameTransport_eq_iff (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r : FrameLifts) :
    frameTransport hp γ a b = r ↔
      hp.isCoveringMap.monodromy (.mk γ) a = frameRelabel hp r⁻¹ b := by
  rw [frameTransport_endpoint hp γ a b]
  constructor
  · rintro rfl
    rfl
  · intro h
    apply inv_injective
    exact hp.isCancelSMul.right_cancel _ _ b.val (congrArg Subtype.val h)

theorem frameTransport_of_lift (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r : FrameLifts)
    (Γ : C(unitInterval, E)) (hΓ : π ∘ Γ = γ) (h₀ : Γ 0 = a.val) (h₁ : Γ 1 = r⁻¹ • b.val) :
    frameTransport hp γ a b = r := by
  apply (frameTransport_eq_iff hp γ a b r).mpr
  exact Subtype.ext ((hp.isCoveringMap.monodromy_eq_apply_one hΓ h₀).trans h₁)

@[simp] theorem frameTransport_refl (a : π ⁻¹' {x}) : frameTransport hp (Path.refl x) a a = 1 := by
  simp [frameTransport, hp.isCoveringMap.monodromy_refl]

/-- The order of the two factors matters for the quaternion frame group. -/
theorem frameTransport_trans (γ : Path x y) (δ : Path y z)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (c : π ⁻¹' {z}) :
    frameTransport hp (γ.trans δ) a c =
      frameTransport hp δ b c * frameTransport hp γ a b := by
  rw [frameTransport_eq_iff, Path.Homotopic.Quotient.mk_trans,
    hp.isCoveringMap.monodromy_trans_apply, frameTransport_endpoint hp γ a b,
    frameRelabel_monodromy, frameTransport_endpoint hp δ b c, mul_inv_rev, frameRelabel_mul]

theorem frameTransport_homotopic {γ δ : Path x y} (H : γ.Homotopic δ)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    frameTransport hp γ a b = frameTransport hp δ a b := by
  rw [frameTransport, frameTransport, Path.Homotopic.Quotient.eq.mpr H]

theorem frameTransport_symm (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    frameTransport hp γ.symm b a = (frameTransport hp γ a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← frameTransport_trans, frameTransport_homotopic hp (Path.Homotopic.trans_symm γ),
    frameTransport_refl]

theorem frameTransport_relabel (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r s : FrameLifts) :
    frameTransport hp γ (frameRelabel hp r a) (frameRelabel hp s b) =
      s * frameTransport hp γ a b * r⁻¹ := by
  rw [frameTransport_eq_iff, frameRelabel_monodromy, frameTransport_endpoint hp γ a b,
    ← frameRelabel_mul, ← frameRelabel_mul]
  simp [mul_assoc]

theorem frameTransport_cast {x' y' : M} (γ : Path x y) (hx : x' = x) (hy : y' = y)
    (a : π ⁻¹' {x'}) (b : π ⁻¹' {y'}) :
    frameTransport hp (γ.cast hx hy) a b =
      frameTransport hp γ ⟨a.val, a.property.trans hx⟩ ⟨b.val, b.property.trans hy⟩ := by
  subst x'
  subst y'
  rfl

/-- The axis flags are constant along a lifted path because their target is discrete. -/
theorem frameTransport_project (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (frameAxes : FrameAxes E) :
    project (frameTransport hp γ a b) =
      ((frameAxes.axis a.val).1 ^^ (frameAxes.axis b.val).1, (frameAxes.axis a.val).2 ^^ (frameAxes.axis
        b.val).2) := by
  have hc := (frameAxes.cont.comp (hp.isCoveringMap.liftPath γ a.val
    (γ.source.trans a.property.symm)).continuous).isConst_of_preconnectedSpace 0 1
  rw [Function.comp_apply, Function.comp_apply, hp.isCoveringMap.liftPath_zero,
    frameTransport_lift_endpoint hp γ a b, frameAxes.equiv, project_inv] at hc
  rw [hc]
  simp

/-- A loop has scalar holonomy whenever a continuous pair of axes has been specified. -/
theorem frameTransport_loop (γ : Path x x) (a : π ⁻¹' {x}) (frameAxes : FrameAxes E) :
    frameTransport hp γ a a = 1 ∨ frameTransport hp γ a a = deck := by
  have h : project (frameTransport hp γ a a) = project 1 := by
    rw [frameTransport_project hp γ a a frameAxes]
    simp
  simpa only [one_mul] using (project_fiber _ _).mp h

theorem frameTransport_loop_independent (γ : Path x x) (a b : π ⁻¹' {x}) (frameAxes : FrameAxes E) :
    frameTransport hp γ a a = frameTransport hp γ b b := by
  obtain ⟨r, hr⟩ := hp.exists_toPermFiber_eq a b
  change frameRelabel hp r a = b at hr
  rw [← hr, frameTransport_relabel]
  rcases frameTransport_loop hp γ a frameAxes with h | h
  · simp [h]
  · rw [h, ← deck_comm, mul_inv_cancel_right]

theorem frameTransport_loop_symm (γ : Path x x) (a : π ⁻¹' {x}) (frameAxes : FrameAxes E) :
    frameTransport hp γ.symm a a = frameTransport hp γ a a := by
  rw [frameTransport_symm]
  rcases frameTransport_loop hp γ a frameAxes with h | h
  · simp [h]
  · rw [h]
    exact (eq_inv_of_mul_eq_one_left deck_sq).symm

end Wormholes.SmoothOne
