module

public import Mathlib

/-!
# Unitary matrix actions and their tensor products

An action is specified by its matrices, with multiplication and adjoint
laws. The Kronecker product gives an action of a product group, and its
trace is the product of the two traces.
-/

@[expose] public noncomputable section

open scoped Classical Kronecker

namespace Wormholes

/-- A group action by complex matrices whose adjoints act as inverses. -/
structure MatrixAction (G E : Type*) [Group G] [Fintype E] where
  mat : G → Matrix E E ℂ
  one : mat 1 = 1
  mul : ∀ g h, mat (g * h) = mat g * mat h
  dagger : ∀ g, (mat g).conjTranspose = mat g⁻¹

namespace MatrixAction

variable {G H E F : Type*} [Group G] [Group H] [Fintype E] [Fintype F]

/-- The tensor product of two matrix actions is an action of the product group. -/
def tensor (L : MatrixAction G E) (R : MatrixAction H F) :
    MatrixAction (G × H) (E × F) where
  mat g := L.mat g.1 ⊗ₖ R.mat g.2
  one := by
    rw [Prod.fst_one, Prod.snd_one, L.one, R.one, Matrix.one_kronecker_one]
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  mul g h := by
    rw [Prod.fst_mul, Prod.snd_mul, L.mul, R.mul, Matrix.mul_kronecker_mul]
  dagger g := by
    rw [Matrix.conjTranspose_kronecker, L.dagger, R.dagger]
    rfl

@[simp]
theorem tensor_mat (L : MatrixAction G E) (R : MatrixAction H F) (g : G × H) :
    (L.tensor R).mat g = L.mat g.1 ⊗ₖ R.mat g.2 := rfl

/-- The character of a tensor action factors as the product of the characters. -/
theorem trace_tensor (L : MatrixAction G E) (R : MatrixAction H F) (g : G × H) :
    ((L.tensor R).mat g).trace = (L.mat g.1).trace * (R.mat g.2).trace :=
  Matrix.trace_kronecker _ _

end MatrixAction
end Wormholes
