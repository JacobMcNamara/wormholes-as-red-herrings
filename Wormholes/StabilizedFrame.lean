module

public import Wormholes.StabilizedFrameCover

/-!
# The stabilized action of Pin⁻ point maps

An isomorphism of presented points is equivalent to a quaternion with
the prescribed projections on both axes. Conjugation reverses the
auxiliary direction, without changing the quaternion. Duality
reverses only the normal direction. The two directions determine the sign
of the lift of a rotation by π.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPoint.Stable

variable {A B C D : Point}

/-- The coefficient of a point isomorphism in the fourth-root presentation. -/
def index (f : Iso A B) : ZMod 4 := Classical.choose f.lift_exists

@[simp] theorem lift_index (f : Iso A B) : lift (index f) = f.label :=
  (Classical.choose_spec f.lift_exists).1

@[simp] theorem cover_index (f : Iso A B) : cover (index f) = (A.negativeNormal ^^ B.negativeNormal) :=
  (Classical.choose_spec f.lift_exists).2

theorem index_eq (f : Iso A B) (k : ZMod 4) (hk : lift k = f.label) : index f = k :=
  lift_injective ((lift_index f).trans hk.symm)

def realize (f : Iso A B) : FrameLifts := frameElement A B (index f)

theorem realize_of_lift (f : Iso A B) (k : ZMod 4) (hk : lift k = f.label) :
    realize f = frameElement A B k := congrArg (frameElement A B) (index_eq f k hk)

@[simp] theorem project_realize (f : Iso A B) :
    project (realize f) = (A.negativeNormal ^^ B.negativeNormal, A.negativeGauge ^^ B.negativeGauge) := by
  rw [realize, project_frameElement, cover_index]

theorem realize_injective (A B : Point) : Function.Injective (realize (A := A) (B := B)) := by
  intro f g h
  have hi : index f = index g := frameElement_injective A B h
  exact Iso.ext ((lift_index f).symm.trans ((congrArg lift hi).trans (lift_index g)))

/-- The quaternion realizes a unique point isomorphism precisely when it
transports both specified directions. -/
theorem realize_iff (A B : Point) (q : FrameLifts) :
    (∃! f : Iso A B, realize f = q) ↔ project q = (A.negativeNormal ^^ B.negativeNormal,
      A.negativeGauge ^^ B.negativeGauge) := by
  constructor
  · rintro ⟨f, rfl, _⟩
    exact project_realize f
  · intro h
    obtain ⟨k, rfl, _⟩ := (frameElement_iff A B q).mpr (congrArg Prod.snd h)
    have hk : cover k = (A.negativeNormal ^^ B.negativeNormal) := by
      rw [project_frameElement] at h
      exact congrArg Prod.fst h
    let f : Iso A B := ⟨lift k, by rw [lift_sq, hk, sign_xor]; rfl⟩
    have hf := realize_of_lift f k rfl
    exact ⟨f, hf, fun g hg => realize_injective A B (hg.trans hf.symm)⟩

def realizeEquiv (A B : Point) :
    Iso A B ≃ {q : FrameLifts // project q = (A.negativeNormal ^^ B.negativeNormal,
      A.negativeGauge ^^ B.negativeGauge)} :=
  Equiv.ofBijective (fun f => ⟨realize f, project_realize f⟩) (by
    constructor
    · intro f g h
      exact realize_injective A B (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      obtain ⟨f, hf, _⟩ := (realize_iff A B q).mpr hq
      exact ⟨f, Subtype.ext hf⟩)

@[simp] theorem realize_reindex (f : Iso A B) (h : A = C) (k : B = D) :
    realize (f.reindex h k) = realize f := by
  subst C D
  rfl

@[simp] theorem realize_ident (A : Point) : realize (ident A) = 1 := by
  rw [realize_of_lift _ 0 lift_zero, frameElement_zero]

theorem realize_comp (g : Iso B C) (f : Iso A B) :
    realize (comp g f) = realize g * realize f := by
  rw [realize_of_lift _ (index g + index f) (by rw [lift_add, lift_index, lift_index, comp_label]),
    frameElement_comp]
  rfl

@[simp] theorem realize_inv (f : Iso A B) : realize (inv f) = (realize f)⁻¹ := by
  rw [realize_of_lift _ (-(index f)) (by rw [lift_neg, lift_index, inv_label]), frameElement_inv]
  rfl

@[simp] theorem realize_bar (f : Iso A B) : realize (barIso f) = realize f := by
  rw [realize_of_lift _ _ (barIso_lift f _ (lift_index f)), frameElement_bar]
  rfl

@[simp] theorem realize_inverseDualIso (f : Iso A B) : realize (inverseDualIso f) = realize f :=
  realize_of_lift _ (index f) (lift_index f)

@[simp] theorem realize_dual (f : Iso A B) : realize (dualHom f) = (realize f)⁻¹ := by
  rw [dualHom, realize_inv, realize_inverseDualIso]

@[simp] theorem realize_dagger (f : Iso A B) : realize (dagger f) = (realize f)⁻¹ := by
  rw [dagger_inv, realize_inv]

/-- Written in a common frame, the Hermitian structure is the product of
the two reflections with sign determined by the two chosen directions. -/
theorem realize_rho (A : Point) :
    realize (rho A) = (if A.negativeGauge ^^ A.negativeNormal then deck else 1) * (auxiliaryLift *
      tangentLift) := by
  have hn : lift (if A.negativeNormal then 2 else 0) = normal A := by
    unfold normal sign
    cases A.negativeNormal <;> simp
  rw [realize_of_lift _ (gaugeIndex A + (if A.negativeNormal then 2 else 0) + 1) (by
    rw [lift_add, lift_add, lift_gaugeIndex, hn, lift_one, rho_label, rhoLabel])]
  rcases A with ⟨x, d⟩
  cases x <;> cases d <;> decide

theorem project_rho (A : Point) : project (realize (rho A)) = (true, true) := by
  rw [project_realize]
  simp [dual, bar]

theorem realize_rho_bar (A : Point) : realize (rho (bar A)) = (realize (rho A))⁻¹ := by
  rw [realize_rho, realize_rho]
  rcases A with ⟨x, d⟩
  cases x <;> cases d <;> decide

theorem realize_rho_dual (A : Point) : realize (rho (dual A)) = (realize (rho A))⁻¹ := by
  rw [realize_rho, realize_rho]
  rcases A with ⟨x, d⟩
  cases x <;> cases d <;> decide

/-- The Hermitian structure is equivariant for every permitted change of frame. -/
theorem realize_rho_natural (f : Iso A B) :
    realize (rho B) * realize f = realize f * realize (rho A) := by
  have h := realize_dagger f
  rw [dagger, realize_comp, realize_inv, realize_comp, realize_dual, realize_bar,
    inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h

theorem realize_twist (A : Point) : realize (twist A) = deck := by
  rw [twist, realize_reindex, realize_comp, realize_rho_dual, realize_rho_bar, _root_.inv_inv]
  exact square_of_reversal _ (by rw [project_rho]; decide)

/-- The distinguished isomorphism to the conjugate point lifts reversal
of the auxiliary axis, with no tangent reversal. -/
theorem realize_reflection (A : Point) : realize (reflection A) =
    (if A.negativeGauge then deck else 1) * auxiliaryLift := by
  rw [realize_of_lift _ 0 lift_zero]
  rcases A with ⟨x, d⟩
  cases x <;> cases d <;> decide

theorem project_reflection (f : Iso A (bar A)) :
    project (realize f) = (false, true) := by
  rw [project_realize]
  simp [bar]

/-- The square is independent of the choice between the two reflection
lifts. It follows from the quaternion action alone. -/
theorem reflection_square (f : Iso A (bar A)) :
    realize (barIso f) * realize f = deck := by
  rw [realize_bar]
  exact square_of_reversal _ (by rw [project_reflection]; decide)

theorem bar_comp_reflection (f : Iso A (bar A)) :
    (comp (barIso f) f).reindex rfl (bar_bar A) = twist A := by
  apply realize_injective A A
  rw [realize_reindex, realize_comp, reflection_square, realize_twist]

end Wormholes.PinPoint.Stable
