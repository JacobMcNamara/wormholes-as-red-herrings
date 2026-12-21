module

public import Wormholes.PinPointBase

/-!
# Conjugation, duality and the Hermitian structure of a Pin⁻ point

Conjugation of a lift is complex conjugation with the change of gauge
at its two ends. The inverse dual keeps the lift and reverses the normal
directions. `Iso.reindex` only rewrites equal endpoints such as `bar (bar A) = A`.

This auxiliary example uses (3.19) as printed in v1. Here ρ_{Ā^∨} ∘ ρ_A
has label −1. See the Pin⁺ examples for the convention of Theorem 1.1.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace Wormholes.PinPoint

variable {A B C : Point}

/-- Reversing the directions at both ends leaves the underlying lift alone. -/
def inverseDualIso (f : Iso A B) : Iso (dual A) (dual B) :=
  ⟨f.label, by rw [f.sq, normal_dual, normal_dual, neg_mul_neg]⟩

/-- Contravariant duality on boundary maps. -/
def dualHom (f : Iso A B) : Iso (dual B) (dual A) := inv (inverseDualIso f)

def barIso (f : Iso A B) : Iso (bar A) (bar B) :=
  ⟨gauge A * gauge B * conj f.label, by
    rw [mul_pow, mul_pow, gauge_sq, gauge_sq, ← map_pow, f.sq, map_mul,
      normal_conj, normal_conj, normal_bar, normal_bar, one_mul, one_mul]⟩

@[simp] theorem inverseDualIso_label (f : Iso A B) : (inverseDualIso f).label = f.label := rfl

@[simp] theorem dualHom_label (f : Iso A B) : (dualHom f).label = conj f.label := rfl

@[simp] theorem barIso_label (f : Iso A B) :
    (barIso f).label = gauge A * gauge B * conj f.label := rfl

@[simp] theorem inverseDualIso_ident (A : Point) : inverseDualIso (ident A) = ident (dual A) := by
  ext; simp

@[simp] theorem dualHom_ident (A : Point) : dualHom (ident A) = ident (dual A) := by
  ext; simp

@[simp] theorem barIso_ident (A : Point) : barIso (ident A) = ident (bar A) := by
  ext; simp

theorem inverseDualIso_comp (g : Iso B C) (f : Iso A B) :
    inverseDualIso (comp g f) = comp (inverseDualIso g) (inverseDualIso f) := by ext; simp

theorem dualHom_comp (g : Iso B C) (f : Iso A B) :
    dualHom (comp g f) = comp (dualHom f) (dualHom g) := by ext; simp [mul_comm]

theorem barIso_comp (g : Iso B C) (f : Iso A B) :
    barIso (comp g f) = comp (barIso g) (barIso f) := by
  ext
  simp only [barIso_label, comp_label, map_mul]
  calc
    _ = gauge B ^ 2 * (gauge A * gauge C * (conj g.label * conj f.label)) := by
      rw [gauge_sq, one_mul]
    _ = _ := by ring

theorem inverseDualIso_twice (f : Iso A B) :
    (inverseDualIso (inverseDualIso f)).reindex (dual_dual _) (dual_dual _) = f := by ext; simp

theorem dualHom_twice (f : Iso A B) :
    (dualHom (dualHom f)).reindex (dual_dual _) (dual_dual _) = f := by ext; simp

theorem barIso_twice (f : Iso A B) :
    (barIso (barIso f)).reindex (bar_bar _) (bar_bar _) = f := by
  ext
  simp only [Iso.reindex_label, barIso_label, gauge_bar, map_mul, gauge_conj,
    starRingEnd_self_apply, neg_mul_neg]
  rw [← mul_assoc, ← pow_two, mul_pow, gauge_sq, gauge_sq, one_mul, one_mul]

theorem inverseDualIso_barIso (f : Iso A B) : inverseDualIso (barIso f) = barIso (inverseDualIso f) := by
  ext; simp

theorem dualHom_barIso (f : Iso A B) : dualHom (barIso f) = barIso (dualHom f) := by
  ext; simp [mul_comm]

def rhoLabel (A : Point) : ℂ := gauge A * normal A * Complex.I

def rho (A : Point) : Iso A (dual (bar A)) :=
  ⟨rhoLabel A, by
    simp [rhoLabel, mul_pow, Complex.I_sq]⟩

@[simp] theorem rho_label (A : Point) : (rho A).label = rhoLabel A := rfl

@[simp] theorem rhoLabel_bar (A : Point) : rhoLabel (bar A) = -rhoLabel A := by
  simp [rhoLabel]

@[simp] theorem rhoLabel_dual (A : Point) : rhoLabel (dual A) = -rhoLabel A := by
  simp [rhoLabel]

@[simp] theorem rhoLabel_conj (A : Point) : conj (rhoLabel A) = -rhoLabel A := by
  simp [rhoLabel]

@[simp] theorem rhoLabel_sq (A : Point) : rhoLabel A ^ 2 = -1 := by
  simpa only [rho_label, normal_dual, normal_bar, mul_neg, normal_mul_self] using (rho A).sq

@[simp] theorem rhoLabel_inv (A : Point) : (rhoLabel A)⁻¹ = -rhoLabel A :=
  (inv_of_fourth (rho A).fourth).trans (rhoLabel_conj A)

/-- For this Pin⁻ point, θ_A is ρ_{Ā^∨} ∘ ρ_A as in (3.19) of v1. -/
def twist (A : Point) : Iso A A :=
  (comp (rho (dual (bar A))) (rho A)).reindex rfl (conjugate_dual_twice A)

@[simp] theorem twist_label (A : Point) : (twist A).label = -1 := by
  simp [twist, ← pow_two]

theorem twist_twice (A : Point) : comp (twist A) (twist A) = ident A := by ext; simp

theorem twist_natural (f : Iso A B) : comp (twist B) f = comp f (twist A) := by ext; simp

@[simp] theorem bar_dual_bar (A : Point) : bar (dual (bar A)) = dual A := by
  rw [← dual_bar, bar_bar]

/-- The three expressions in each chain of Appendix A have identical
endpoints after simplifying the strict involutions. -/
def barRho (A : Point) : Iso (bar A) (dual A) :=
  (barIso (rho A)).reindex rfl (bar_dual_bar A)

def dualRho (A : Point) : Iso (bar A) (dual A) :=
  (dualHom (rho A)).reindex (dual_dual _) rfl

def barDualRho (A : Point) : Iso A (dual (bar A)) :=
  (dualHom (barIso (rho A))).reindex (conjugate_dual_twice _) rfl

theorem bar_rho_twist (A : Point) :
    barRho A = comp ((rho (bar A)).reindex rfl (bar_dual_bar A)) (inv (twist (bar A))) := by
  ext; simp [barRho, Iso.reindex]

theorem bar_rho_dual_inv (A : Point) :
    barRho A = (inv (rho (dual A))).reindex (dual_dual (bar A)) rfl := by
  ext; simp [barRho, Iso.reindex]

theorem dual_rho_twist (A : Point) :
    dualRho A = comp ((inv (rho (dual A))).reindex (dual_dual (bar A)) rfl)
      (twist (bar A)) := by
  ext; simp [dualRho, Iso.reindex]

theorem dual_rho_bar (A : Point) :
    dualRho A = (rho (bar A)).reindex rfl (bar_dual_bar A) := by
  ext; simp [dualRho, Iso.reindex]

theorem bar_dual_rho_inv (A : Point) :
    barDualRho A = (inv (rho (dual (bar A)))).reindex (conjugate_dual_twice A) rfl := by
  ext; simp [barDualRho]

theorem bar_dual_rho_twist (A : Point) :
    barDualRho A = comp (rho A) (twist A) := by
  ext; simp [barDualRho]

theorem bar_twist (A : Point) : barIso (twist A) = twist (bar A) := by ext; simp

theorem dual_twist (A : Point) : dualHom (twist A) = twist (dual A) := by ext; simp

/-- The two endpoint gauge changes cancel those in the Hermitian structures. -/
theorem rho_factors (A B : Point) (z : ℂ) :
    (rhoLabel B)⁻¹ * (gauge A * gauge B) * z * rhoLabel A =
      normal A * normal B * z := by
  rw [rhoLabel_inv, rhoLabel, rhoLabel]
  calc
    _ = -(gauge A ^ 2 * gauge B ^ 2 * Complex.I ^ 2) * (normal A * normal B * z) := by ring
    _ = _ := by rw [gauge_sq, gauge_sq, Complex.I_sq, one_mul, one_mul, neg_neg, one_mul]

def dagger (f : Iso A B) : Iso B A :=
  comp (inv (rho A)) (comp (dualHom (barIso f)) (rho B))

theorem dagger_inv (f : Iso A B) : dagger f = inv f := by
  ext
  simp only [dagger, comp_label, inv_label, rho_label, dualHom_label, barIso_label,
    map_mul, gauge_conj, starRingEnd_self_apply]
  calc
    _ = (rhoLabel A)⁻¹ * (gauge B * gauge A) * f.label * rhoLabel B := by
      rw [rhoLabel_inv, rhoLabel_conj]
      ring
    _ = conj f.label := by
      rw [rho_factors, mul_comm (normal B), ← f.sq]
      calc
        _ = (f.label ^ 4) * conj f.label := by
          rw [show (4 : ℕ) = 2 + 1 + 1 by decide, pow_succ f.label (2 + 1),
            mul_assoc (f.label ^ (2 + 1)), f.mul_conj, mul_one, pow_succ f.label 2]
        _ = _ := by rw [f.fourth, one_mul]

@[simp] theorem dagger_dagger (f : Iso A B) : dagger (dagger f) = f := by
  rw [dagger_inv, dagger_inv, inv_inv]

/-- Reflection between the two presentations of the point. -/
def reflection (A : Point) : Iso A (bar A) := ⟨1, by simp⟩

@[simp] theorem reflection_label (A : Point) : (reflection A).label = 1 := rfl

theorem bar_reflection_comp_reflection (A : Point) :
    (comp (barIso (reflection A)) (reflection A)).reindex rfl (bar_bar A) = twist A := by
  ext; simp

/-- For an interval with both ends marked outward, the transport sign
in the dagger is the negative of the original transport. -/
theorem interval_dagger (A B : Point) (t : ℂ) (ht : t ^ 2 = -(normal A * normal B)) :
    (rhoLabel B)⁻¹ * (gauge A * gauge B) * conj t * rhoLabel A = -t := by
  have h : t * conj t = 1 := (Interval.mk (A := A) (B := B) t ht).mul_conj
  rw [rho_factors, ← neg_eq_iff_eq_neg.mpr ht, neg_mul, pow_two, mul_assoc, h, mul_one]

end Wormholes.PinPoint
