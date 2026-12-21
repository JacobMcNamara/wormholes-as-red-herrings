module

public import Wormholes.PolynomialTest
public import Wormholes.ComplexCoordinates

/-!
# Computing real and imaginary test vectors

Entries are pairs of real coordinates. These formulas compute test
vectors for the scalar, linear and quadratic expressions used by the
tensorator equations. No commutation is needed for these formulas.
-/

@[expose] public noncomputable section

namespace Wormholes.ComplexCoordinates

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : E × Bool → Module.End ℝ V) (v : V) (N : Submodule ℝ V)

/-- Real and imaginary parts of a polynomial expression tested at a vector. -/
def Tests (p : Expr E) (a : V × V) : Prop :=
  PolynomialTest X v N p.1 a.1 ∧ PolynomialTest X v N p.2 a.2

def constantVec (c : ℂ) : V × V := (c.re • v, c.im • v)

def timesEntry (a : V × V) (e : E) : V × V :=
  (X (e,false) a.1 - X (e,true) a.2, X (e,true) a.1 + X (e,false) a.2)

def adjointVec (e : E) : V × V := (X (e,false) v, -X (e,true) v)

namespace Tests

variable {X v N} {p q : Expr E} {a b : V × V}

theorem add (hp : Tests X v N p a) (hq : Tests X v N q b) :
    Tests X v N (p + q) (a + b) :=
  ⟨hp.1.add hq.1, hp.2.add hq.2⟩

theorem sub (hp : Tests X v N p a) (hq : Tests X v N q b) :
    Tests X v N (p - q) (a - b) :=
  ⟨hp.1.sub hq.1, hp.2.sub hq.2⟩

theorem sum {J : Type*} (s : Finset J) (p : J → Expr E) (a : J → V × V)
    (h : ∀ i ∈ s, Tests X v N (p i) (a i)) :
    Tests X v N (∑ i ∈ s, p i) (∑ i ∈ s, a i) := by
  unfold Tests
  simp only [Prod.fst_sum, Prod.snd_sum]
  exact ⟨PolynomialTest.sum _ _ _ (fun i hi => (h i hi).1),
    PolynomialTest.sum _ _ _ (fun i hi => (h i hi).2)⟩

theorem constant (c : ℂ) : Tests X v N (scalar c) (constantVec v c) :=
  ⟨PolynomialTest.const c.re, PolynomialTest.const c.im⟩

theorem adjoint (e : E) : Tests X v N (conjugate (variableAt e)) (adjointVec X v e) := by
  have h (i : E × Bool) : PolynomialTest X v N (MvPolynomial.X i) (X i v) := by
    simpa only [one_mul] using PolynomialTest.mul_X (X := X) (v := v) (N := N)
      i PolynomialTest.one
  exact ⟨h (e,false), (h (e,true)).neg⟩

theorem entry (hp : Tests X v N p a) (e : E) :
    Tests X v N (times p (variableAt e)) (timesEntry X a e) :=
  ⟨(hp.1.mul_X (e,false)).sub (hp.2.mul_X (e,true)),
   (hp.1.mul_X (e,true)).add (hp.2.mul_X (e,false))⟩

theorem vanish (hp : Tests X v N p a) (hz : a.1 ∈ N ∧ a.2 ∈ N) :
    Tests X v N p (0,0) := by
  constructor
  · apply hp.1.congr
    rw [zero_sub]
    exact N.neg_mem hz.1
  · apply hp.2.congr
    rw [zero_sub]
    exact N.neg_mem hz.2

end Tests
end Wormholes.ComplexCoordinates
