module

public import Wormholes.LinearMoments

/-!
# Forms and symmetric operators on the radical quotient

A symmetric bilinear form descends to the quotient by its kernel.
Operators symmetric for the original form preserve that kernel and hence
act on the quotient, where identities modulo the radical become identities.
-/

@[expose] public noncomputable section

namespace Wormholes.FormRadical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- The module obtained by removing the radical of the form. -/
abbrev Space := V ⧸ LinearMap.ker b

/-- The symmetric form on the radical quotient. -/
def form (hb : ∀ x y, b x y = b y x) :
    Space b →ₗ[ℝ] Space b →ₗ[ℝ] ℝ :=
  b.liftQ₂ (LinearMap.ker b) (LinearMap.ker b) le_rfl (by
    intro x hx
    change b.flip x = 0
    ext y
    change b y x = 0
    rw [hb y x, show b x = 0 from hx, LinearMap.zero_apply])

@[simp]
theorem form_mkQ (hb : ∀ x y, b x y = b y x) (x y : V) :
    form b hb ((LinearMap.ker b).mkQ x) ((LinearMap.ker b).mkQ y) = b x y :=
  rfl

theorem form_symmetric (hb : ∀ x y, b x y = b y x) (x y : Space b) :
    form b hb x y = form b hb y x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact hb x y

theorem form_nonneg (hb : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x)
    (x : Space b) : 0 ≤ form b hb x x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact hp x

/-- The descended form has zero radical. -/
theorem form_separating (hb : ∀ x y, b x y = b y x) (x : Space b)
    (hx : ∀ y, form b hb x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.ker b)).mpr
    change b x = 0
    ext y
    exact hx ((LinearMap.ker b).mkQ y)

/-- An operator symmetric for the form induces an operator on its radical quotient. -/
def map (X : Module.End ℝ V) (hx : ∀ x y, b (X x) y = b x (X y)) :
    Module.End ℝ (Space b) :=
  (LinearMap.ker b).mapQ (LinearMap.ker b) X (by
    intro x h
    change b (X x) = 0
    ext y
    rw [hx, LinearMap.mem_ker.mp h]
    rfl)

@[simp]
theorem map_mkQ (X : Module.End ℝ V) (hx : ∀ x y, b (X x) y = b x (X y))
    (x : V) : map b X hx ((LinearMap.ker b).mkQ x) =
      (LinearMap.ker b).mkQ (X x) :=
  rfl

theorem map_symmetric (hb : ∀ x y, b x y = b y x) (X : Module.End ℝ V)
    (hx : ∀ x y, b (X x) y = b x (X y)) (x y : Space b) :
    form b hb (map b X hx x) y = form b hb x (map b X hx y) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact hx x y

/-- Equality of the two compositions against every form test gives commuting
operators on the radical quotient. -/
theorem map_commute (X : Module.End ℝ V) (hx : ∀ x y, b (X x) y = b x (X y))
    (Y : Module.End ℝ V) (hy : ∀ x y, b (Y x) y = b x (Y y))
    (hcomm : ∀ x y, b (X (Y x)) y = b (Y (X x)) y) :
    Commute (map b X hx) (map b Y hy) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (LinearMap.ker b).mkQ_surjective z
  change (LinearMap.ker b).mkQ (X (Y x)) = (LinearMap.ker b).mkQ (Y (X x))
  apply (Submodule.Quotient.eq (LinearMap.ker b)).mpr
  change b (X (Y x) - Y (X x)) = 0
  ext y
  simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, hcomm, sub_self]

end Wormholes.FormRadical
