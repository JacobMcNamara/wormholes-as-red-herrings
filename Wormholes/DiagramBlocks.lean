module

public import Wormholes.MatrixDiagrams
public import Wormholes.MatrixSlices

/-!
# Finite direct sums of paired matrix diagrams

The blocks vary independently. In particular, agreement of traces
on each endomorphism space implies agreement on every matrix in the
paired star algebra of a finite direct sum.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C) [Fintype I]

abbrev Total (E : I → Type*) := Matrix (Σ i, E i) (Σ i, E i) ℂ

def blocks : StarSubalgebra ℂ (Total E × Total C) where
  carrier := {p | ∀ i j, (slice p.1 i j, slice p.2 i j) ∈ diagrams.hom i j}
  add_mem' := by
    intro a b ha hb i j
    exact (diagrams.hom i j).add_mem (ha i j) (hb i j)
  mul_mem' := by
    intro a b ha hb i k
    change (slice (a.1 * b.1) i k, slice (a.2 * b.2) i k) ∈ _
    rw [slice_mul, slice_mul]
    let f := fun j => (slice a.1 i j * slice b.1 j k, slice a.2 i j * slice b.2 j k)
    have ht : (∑ j, f j) ∈ diagrams.hom i k :=
      (diagrams.hom i k).sum_mem (fun j _ => diagrams.comp _ _ (ha i j) (hb j k))
    convert ht using 1
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, f]
  algebraMap_mem' := by
    intro r i j
    rw [Algebra.algebraMap_eq_smul_one]
    change (slice (r • (1 : Total E)) i j, slice (r • (1 : Total C)) i j) ∈ _
    rw [slice_smul, slice_smul]
    by_cases h : i = j
    · subst j
      rw [slice_one_self, slice_one_self]
      exact (diagrams.hom i i).smul_mem r (diagrams.identity i)
    · rw [slice_one_ne h, slice_one_ne h, smul_zero, smul_zero]
      exact (diagrams.hom i j).zero_mem
  star_mem' := by
    intro a ha i j
    exact diagrams.dagger _ (ha j i)

theorem blocks_trace (a : Total E × Total C) (ha : a ∈ diagrams.blocks) :
    a.1.trace = a.2.trace := by
  rw [trace_slices, trace_slices]
  exact Finset.sum_congr rfl fun i _ => diagrams.trace_eq _ (ha i i)

end MatrixDiagrams
end Wormholes
