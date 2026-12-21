module

public import Mathlib

/-!
# Real coordinates for complex polynomial equations

Each complex unknown has two real coordinates. We use pairs of real
polynomials to encode complex expressions, with an explicit complex
multiplication and conjugation. Both coordinates of a residual will
be generators of the real ideal of relations.
-/

@[expose] public noncomputable section

namespace Wormholes.ComplexCoordinates

variable {E : Type*}

abbrev Poly (E : Type*) := MvPolynomial (E × Bool) ℝ
abbrev Expr (E : Type*) := Poly E × Poly E

def coord (v : E × Bool → ℝ) (e : E) : ℂ := ⟨v (e, false), v (e, true)⟩

def flatten (x : E → ℂ) (p : E × Bool) : ℝ :=
  if p.2 then (x p.1).im else (x p.1).re

theorem coord_flatten (x : E → ℂ) : coord (flatten x) = x := by
  funext e
  rfl

def read (v : E × Bool → ℝ) : Expr E →+ ℂ where
  toFun p := ⟨MvPolynomial.eval v p.1, MvPolynomial.eval v p.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' p q := by apply Complex.ext <;> simp

theorem read_zero (v : E × Bool → ℝ) (p : Expr E) :
    read v p = 0 ↔ MvPolynomial.eval v p.1 = 0 ∧ MvPolynomial.eval v p.2 = 0 :=
  Complex.ext_iff

def scalar (a : ℂ) : Expr E := (MvPolynomial.C a.re, MvPolynomial.C a.im)

def variableAt (e : E) : Expr E := (MvPolynomial.X (e, false), MvPolynomial.X (e, true))

def times (a b : Expr E) : Expr E :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def conjugate (a : Expr E) : Expr E := (a.1, -a.2)

theorem read_scalar (v : E × Bool → ℝ) (a : ℂ) : read v (scalar a) = a := by
  apply Complex.ext <;> simp [read, scalar]

theorem read_variable (v : E × Bool → ℝ) (e : E) :
    read v (variableAt e) = coord v e := by
  apply Complex.ext <;> simp [read, variableAt, coord]

theorem read_times (v : E × Bool → ℝ) (a b : Expr E) :
    read v (times a b) = read v a * read v b := by
  apply Complex.ext <;> simp [read, times, Complex.mul_re, Complex.mul_im]

theorem read_conjugate (v : E × Bool → ℝ) (a : Expr E) :
    read v (conjugate a) = star (read v a) := by
  apply Complex.ext <;> simp [read, conjugate]

end Wormholes.ComplexCoordinates
