module

public import Wormholes.KernelBalance
public import Wormholes.FormGram

/-!
# The form on finite sums of matrix tests

The diagram kernel extends to a nonnegative real bilinear form. The
elementary linearity and transport relations lie in its left radical.
They can therefore be used on formal sums without introducing a Hilbert
space completion or any coordinate choices.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

namespace MatrixDiagrams

abbrev Tests (E C : I → Type*) (K : Type*) := MatrixTest E C K →₀ ℝ

def term (x : MatrixTest E C K) : Tests E C K := Finsupp.single x 1

variable (diagrams : MatrixDiagrams E C)

def pairing (diagrams : MatrixDiagrams E C) (K : Type*) [Fintype K] :
    Tests E C K →ₗ[ℝ] Tests E C K →ₗ[ℝ] ℝ :=
  formGram (fun x y => (diagrams.kernel x y).re)

theorem pairing_term (x y : MatrixTest E C K) :
    diagrams.pairing K (term x) (term y) = (diagrams.kernel x y).re := by
  simp [term, pairing]

theorem pairing_nonneg (x : Tests E C K) : 0 ≤ diagrams.pairing K x x := by
  have h := formGram_positive (fun x y : MatrixTest E C K => (diagrams.kernel x y).re)
    (fun s => diagrams.real_kernel_positive (fun j : ↥s => j.val)) (fun _ : Unit => x)
  exact h.diag_nonneg (i := ())

omit [Fintype K] in
/-- Formal differences forced by matrix linearity and by moving diagrams. -/
inductive Elementary (diagrams : MatrixDiagrams E C) (K : Type*) : Tests E C K → Prop
  | matrix (i) (M N : Matrix (C i) K ℂ) (v : E i → ℂ) :
      Elementary diagrams K (term ⟨i,M+N,v⟩ - term ⟨i,M,v⟩ - term ⟨i,N,v⟩)
  | vector (i) (M : Matrix (C i) K ℂ) (v w : E i → ℂ) :
      Elementary diagrams K (term ⟨i,M,v+w⟩ - term ⟨i,M,v⟩ - term ⟨i,M,w⟩)
  | scalar (i) (c : ℂ) (M : Matrix (C i) K ℂ) (v : E i → ℂ) :
      Elementary diagrams K (term ⟨i,c • M,v⟩ - term ⟨i,M,star c • v⟩)
  | real (i) (r : ℝ) (M : Matrix (C i) K ℂ) (v : E i → ℂ) :
      Elementary diagrams K (term ⟨i,(r : ℂ) • M,v⟩ - r • term ⟨i,M,v⟩)
  | move (i j) (a : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j)
      (M : Matrix (C j) K ℂ) (v : E i → ℂ) :
      Elementary diagrams K (term ⟨i,a.2 * M,v⟩ - term ⟨j,M,a.1ᴴ.mulVec v⟩)

def relations (diagrams : MatrixDiagrams E C) (K : Type*) : Submodule ℝ (Tests E C K) :=
  Submodule.span ℝ {x | diagrams.Elementary K x}

theorem elementary_zero (x : Tests E C K) (hx : diagrams.Elementary K x)
    (y : MatrixTest E C K) : diagrams.pairing K x (term y) = 0 := by
  cases hx with
  | matrix i M N v =>
    simp [pairing_term, diagrams.kernel_add_matrix]
  | vector i M v w =>
    simp [pairing_term, diagrams.kernel_add_vector]
  | scalar i c M v =>
    simp [pairing_term, diagrams.kernel_balance]
  | real i r M v =>
    have he : diagrams.kernel ⟨i,(r : ℂ) • M,v⟩ y =
        (r : ℂ) * diagrams.kernel ⟨i,M,v⟩ y := by
      simp [kernel, Matrix.smul_mul, Matrix.smul_mulVec]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, pairing_term,
      pairing_term, he]
    simp
  | move i j a ha M v =>
    simp [pairing_term, diagrams.kernel_move a ha]

theorem relations_zero {x : Tests E C K} (hx : x ∈ diagrams.relations K)
    (y : Tests E C K) : diagrams.pairing K x y = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => simp [hp,hq]
  | smul c p _ hp => simp [hp]
  | mem p hp =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a r =>
      have he : Finsupp.single a r = r • term a := by simp [term]
      rw [he, map_smul, diagrams.elementary_zero p hp, smul_zero]

end MatrixDiagrams
end Wormholes
