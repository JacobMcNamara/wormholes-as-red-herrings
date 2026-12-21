module

public import Mathlib

/-!
# Two matrix evaluations of a system of diagrams

A morphism is represented by a pair of rectangular matrices. The
subspaces of pairs are closed under composition and taking adjoints,
and two evaluations of a closed endomorphism have the same trace.
No compatibility with arbitrary matrices or with tensorators is assumed.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

abbrev MatrixPair (E C : I → Type*) (i j : I) :=
  Matrix (E i) (E j) ℂ × Matrix (C i) (C j) ℂ

structure MatrixDiagrams {I : Type*} (E C : I → Type*)
    [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] where
  hom : ∀ i j, Submodule ℂ (MatrixPair E C i j)
  identity : ∀ i, ((1, 1) : MatrixPair E C i i) ∈ hom i i
  dagger : ∀ {i j} (a : MatrixPair E C i j), a ∈ hom i j → (a.1ᴴ, a.2ᴴ) ∈ hom j i
  comp : ∀ {i j k} (a : MatrixPair E C i j) (b : MatrixPair E C j k),
    a ∈ hom i j → b ∈ hom j k → (a.1 * b.1, a.2 * b.2) ∈ hom i k
  trace_eq : ∀ {i} (a : MatrixPair E C i i), a ∈ hom i i → a.1.trace = a.2.trace

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C) {i j k : I}

/-- Repeated indices are allowed, so this also handles amplification. -/
def restrict (f : J → I) : MatrixDiagrams (fun j => E (f j)) (fun j => C (f j)) where
  hom a b := diagrams.hom (f a) (f b)
  identity a := diagrams.identity (f a)
  dagger a ha := diagrams.dagger a ha
  comp a b ha hb := diagrams.comp a b ha hb
  trace_eq a ha := diagrams.trace_eq a ha

theorem gram (a b : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j) (hb : b ∈ diagrams.hom i j) :
    (a.1ᴴ * b.1).trace = (a.2ᴴ * b.2).trace :=
  diagrams.trace_eq _ (diagrams.comp _ _ (diagrams.dagger _ ha) hb)

theorem eq_zero_iff (a : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j) :
    a.1 = 0 ↔ a.2 = 0 := by
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, diagrams.gram a a ha ha,
    trace_conjTranspose_mul_self_eq_zero_iff]

theorem eq_iff (a b : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j) (hb : b ∈ diagrams.hom i j) :
    a.1 = b.1 ↔ a.2 = b.2 := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := a.2)]
  exact diagrams.eq_zero_iff _ ((diagrams.hom i j).sub_mem ha hb)

/-- Equality of traces against the reverse diagram space separates
the first coordinates of diagram pairs. -/
theorem ext_trace (a b : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j)
    (hb : b ∈ diagrams.hom i j) (h : ∀ d ∈ diagrams.hom j i, (a.1 * d.1).trace = (b.1 * d.1).trace) :
    a = b := by
  have he : a.1 = b.1 := by
    have ht := h _ (diagrams.dagger _ ((diagrams.hom i j).sub_mem ha hb))
    change (a.1 * (a.1 - b.1)ᴴ).trace = (b.1 * (a.1 - b.1)ᴴ).trace at ht
    rw [← sub_eq_zero, ← trace_sub, ← Matrix.sub_mul, trace_mul_comm,
      trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero] at ht
    exact ht
  exact Prod.ext he ((diagrams.eq_iff a b ha hb).mp he)

end MatrixDiagrams
end Wormholes
