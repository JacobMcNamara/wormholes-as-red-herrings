module

public import Mathlib

/-!
# Presented Pin⁻ points

A lift is a fourth root of unity. Squaring gives the underlying element
of O(1). A point records a gauge choice for the conjugation and a marked
normal direction. Changing only the gauge preserves the normal.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace Wormholes.PinPoint

structure Point where
  negativeGauge : Bool
  negativeNormal : Bool
  deriving DecidableEq, Fintype

def sign (b : Bool) : ℂ := if b then -1 else 1

def gauge (A : Point) : ℂ := sign A.negativeGauge

def normal (A : Point) : ℂ := sign A.negativeNormal

def bar (A : Point) : Point := ⟨!A.negativeGauge, A.negativeNormal⟩

def dual (A : Point) : Point := ⟨A.negativeGauge, !A.negativeNormal⟩

@[simp] theorem sign_not (x : Bool) : sign (!x) = -sign x := by cases x <;> simp [sign]

@[simp] theorem sign_sq (x : Bool) : sign x ^ 2 = 1 := by cases x <;> simp [sign]

@[simp] theorem sign_conj (x : Bool) : conj (sign x) = sign x := by cases x <;> simp [sign]

variable (A : Point)

@[simp] theorem bar_bar : bar (bar A) = A := by simp [bar]

@[simp] theorem dual_dual : dual (dual A) = A := by simp [dual]

theorem dual_bar : dual (bar A) = bar (dual A) := rfl

@[simp] theorem conjugate_dual_twice : dual (bar (dual (bar A))) = A := by
  rw [dual_bar, dual_dual, bar_bar]

@[simp] theorem normal_dual : normal (dual A) = -normal A := sign_not _
@[simp] theorem normal_bar : normal (bar A) = normal A := rfl
@[simp] theorem gauge_bar : gauge (bar A) = -gauge A := sign_not _
@[simp] theorem gauge_dual : gauge (dual A) = gauge A := rfl
@[simp] theorem normal_sq : normal A ^ 2 = 1 := sign_sq _
@[simp] theorem gauge_sq : gauge A ^ 2 = 1 := sign_sq _
@[simp] theorem normal_mul_self : normal A * normal A = 1 := by rw [← pow_two, normal_sq]
@[simp] theorem gauge_mul_self : gauge A * gauge A = 1 := by rw [← pow_two, gauge_sq]
@[simp] theorem normal_conj : conj (normal A) = normal A := sign_conj _
@[simp] theorem gauge_conj : conj (gauge A) = gauge A := sign_conj _

/-- Isomorphisms preserve the marked normal. -/
@[ext] structure Iso (A B : Point) where
  label : ℂ
  sq : label ^ 2 = normal A * normal B

/-- Transport between the two outward normals of a connected interval. -/
@[ext] structure Interval (A B : Point) where
  label : ℂ
  sq : label ^ 2 = -(normal A * normal B)

variable {A B C D : Point}

theorem norm_of_fourth {g : ℂ} (h : g ^ 4 = 1) : ‖g‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 4 ≠ 0)).mp
  rw [← norm_pow, h, norm_one]

theorem mul_conj_of_fourth {g : ℂ} (h : g ^ 4 = 1) : g * conj g = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_of_fourth h, one_pow,
    Complex.ofReal_one]

theorem inv_of_fourth {g : ℂ} (h : g ^ 4 = 1) : g⁻¹ = conj g := by
  exact inv_eq_of_mul_eq_one_right (mul_conj_of_fourth h)

theorem Iso.fourth (f : Iso A B) : f.label ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, f.sq, mul_pow, normal_sq, normal_sq, one_mul]

theorem Interval.fourth (f : Interval A B) : f.label ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, f.sq, neg_sq, mul_pow, normal_sq,
    normal_sq, one_mul]

@[simp] theorem Iso.norm (f : Iso A B) : ‖f.label‖ = 1 := norm_of_fourth f.fourth

@[simp] theorem Interval.norm (f : Interval A B) : ‖f.label‖ = 1 := norm_of_fourth f.fourth

@[simp] theorem Iso.mul_conj (f : Iso A B) : f.label * conj f.label = 1 :=
  mul_conj_of_fourth f.fourth

@[simp] theorem Interval.mul_conj (f : Interval A B) : f.label * conj f.label = 1 :=
  mul_conj_of_fourth f.fourth

/-- Relabel along an equality of points. The lift stays unchanged. -/
def Iso.reindex (f : Iso A B) (h : A = C) (k : B = D) : Iso C D :=
  ⟨f.label, by rw [← h, ← k, f.sq]⟩

@[simp] theorem Iso.reindex_label (f : Iso A B) (h : A = C) (k : B = D) :
    (f.reindex h k).label = f.label := rfl

def ident (A : Point) : Iso A A := ⟨1, by simp⟩

def comp (g : Iso B C) (f : Iso A B) : Iso A C :=
  ⟨g.label * f.label, by
    rw [mul_pow, g.sq, f.sq]
    calc
      _ = normal B ^ 2 * (normal A * normal C) := by ring
      _ = _ := by rw [normal_sq, one_mul]⟩

def inv (f : Iso A B) : Iso B A :=
  ⟨conj f.label, by rw [← map_pow, f.sq, map_mul, normal_conj, normal_conj, mul_comm]⟩

@[simp] theorem ident_label (A : Point) : (ident A).label = 1 := rfl
@[simp] theorem comp_label (g : Iso B C) (f : Iso A B) :
    (comp g f).label = g.label * f.label := rfl
@[simp] theorem inv_label (f : Iso A B) : (inv f).label = conj f.label := rfl

@[simp] theorem comp_ident (f : Iso A B) : comp f (ident A) = f := by ext; simp
@[simp] theorem ident_comp (f : Iso A B) : comp (ident B) f = f := by ext; simp
@[simp] theorem comp_inv (f : Iso A B) : comp f (inv f) = ident B := by ext; simp
@[simp] theorem inv_comp (f : Iso A B) : comp (inv f) f = ident A := by
  ext
  rw [comp_label, inv_label, mul_comm, Iso.mul_conj, ident_label]

@[simp] theorem inv_inv (f : Iso A B) : inv (inv f) = f := by ext; simp

theorem comp_assoc (h : Iso C D) (g : Iso B C) (f : Iso A B) :
    comp h (comp g f) = comp (comp h g) f := by ext; simp [mul_assoc]

instance : CategoryTheory.Groupoid Point where
  Hom := Iso
  id := ident
  comp f g := comp g f
  id_comp := comp_ident
  comp_id := ident_comp
  assoc f g h := comp_assoc h g f
  inv := inv
  inv_comp := comp_inv
  comp_inv := inv_comp

end Wormholes.PinPoint
