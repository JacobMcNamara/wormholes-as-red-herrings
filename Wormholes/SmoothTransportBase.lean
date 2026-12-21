module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.Int.Order.Units

/-!
# Sign transport in a principal double covering

The sole covering hypothesis is Mathlib's `IsQuotientCoveringMap π ℤˣ`.
It supplies a free, continuous action transitive on each fiber, together
with the genuine covering-space path and homotopy lifting theorems.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction ℤˣ E] {π : E → X} (hp : IsQuotientCoveringMap π ℤˣ)

/-- Change the chosen point in a fiber by a deck sign. -/
def relabelLift {x : X} (r : ℤˣ) (a : π ⁻¹' {x}) : π ⁻¹' {x} :=
  hp.toPermFiber x r a

@[simp] theorem relabelLift_coe {x : X} (r : ℤˣ) (a : π ⁻¹' {x}) :
    (relabelLift hp r a : E) = r • (a : E) := rfl

@[simp] theorem relabelLift_one {x : X} (a : π ⁻¹' {x}) :
    relabelLift hp 1 a = a := by
  apply Subtype.ext
  exact one_smul _ _

theorem relabelLift_mul {x : X} (r s : ℤˣ) (a : π ⁻¹' {x}) :
    relabelLift hp (r * s) a = relabelLift hp r (relabelLift hp s a) := by
  apply Subtype.ext
  exact mul_smul _ _ _

/-- The endpoint of the uniquely lifted path class with specified initial lift. -/
def endpoint {x y : X} (γ : Path.Homotopic.Quotient x y) (a : π ⁻¹' {x}) :
    π ⁻¹' {y} := hp.isCoveringMap.monodromy γ a

@[simp] theorem endpoint_refl {x : X} (a : π ⁻¹' {x}) :
    endpoint hp (.refl x) a = a := by
  exact congrFun hp.isCoveringMap.monodromy_refl a

theorem endpoint_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) (a : π ⁻¹' {x}) :
    endpoint hp (γ.trans δ) a = endpoint hp δ (endpoint hp γ a) :=
  hp.isCoveringMap.monodromy_trans_apply γ δ a

theorem endpoint_relabel {x y : X} (γ : Path.Homotopic.Quotient x y)
    (r : ℤˣ) (a : π ⁻¹' {x}) :
    endpoint hp γ (relabelLift hp r a) = relabelLift hp r (endpoint hp γ a) :=
  hp.monodromy_toPermFiber (γ := γ) (g := r) (e := a)

/-- Compare the lifted endpoint with the prescribed target lift.
The convention is `endpoint = sign • target`. -/
def classSign {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) : ℤˣ :=
  hp.fiberEquivGroup b (endpoint hp γ a)

theorem classSign_spec {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    classSign hp γ a b • (b : E) = (endpoint hp γ a : E) :=
  hp.fiberEquivGroup_smul_self b

theorem classSign_transport {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    relabelLift hp (classSign hp γ a b) b = endpoint hp γ a :=
  Subtype.ext (classSign_spec hp γ a b)

theorem classSign_eq_iff {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r : ℤˣ) :
    classSign hp γ a b = r ↔ endpoint hp γ a = relabelLift hp r b := by
  constructor
  · rintro rfl
    exact (classSign_transport hp γ a b).symm
  · intro he
    apply hp.isCancelSMul.right_cancel _ _ (b : E)
    exact (classSign_spec hp γ a b).trans (congrArg Subtype.val he)

@[simp] theorem classSign_refl {x : X} (a : π ⁻¹' {x}) :
    classSign hp (.refl x) a a = 1 := by
  simp [classSign]

/-- Transport signs multiply when paths are traversed successively. -/
theorem classSign_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (c : π ⁻¹' {z}) :
    classSign hp (γ.trans δ) a c = classSign hp γ a b * classSign hp δ b c := by
  apply (classSign_eq_iff hp (γ.trans δ) a c _).2
  rw [endpoint_trans, ← classSign_transport hp γ a b, endpoint_relabel,
    ← classSign_transport hp δ b c, ← relabelLift_mul]

/-- Reversing the path exchanges its lifts and inverts its transport sign. -/
theorem classSign_symm {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    classSign hp γ.symm b a = (classSign hp γ a b)⁻¹ := by
  have he : classSign hp γ a b * classSign hp γ.symm b a = 1 := by
    rw [← classSign_trans, Path.Homotopic.Quotient.trans_symm, classSign_refl]
  exact mul_left_cancel (he.trans (mul_inv_cancel (classSign hp γ a b)).symm)

/-- The two endpoint lifts can be changed independently. -/
theorem classSign_relabel {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r s : ℤˣ) :
    classSign hp γ (relabelLift hp r a) (relabelLift hp s b) =
      r * classSign hp γ a b * s⁻¹ := by
  apply (classSign_eq_iff hp γ _ _ _).2
  rw [endpoint_relabel, ← classSign_transport hp γ a b,
    ← relabelLift_mul, ← relabelLift_mul]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- A closed loop's sign is independent of the chosen lift of its basepoint. -/
theorem classSign_loop_independent {x : X} (γ : Path.Homotopic.Quotient x x)
    (a b : π ⁻¹' {x}) : classSign hp γ a a = classSign hp γ b b := by
  obtain ⟨r, hr⟩ := hp.exists_toPermFiber_eq a b
  change relabelLift hp r a = b at hr
  rw [← hr, classSign_relabel]
  rw [mul_comm r (classSign hp γ a a), mul_assoc, mul_inv_cancel, mul_one]

end Wormholes.SmoothOne
