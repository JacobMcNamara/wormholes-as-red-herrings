module

public import Wormholes.ProductTransfer
public import Wormholes.TensorCharacter

/-!
# Spans of matrix actions and character transfer

Character transfer takes values in the linear span of the action matrices
and is determined there by generator trace tests. Tensor products of
matrices in action spans lie in the span of the tensor action.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes
namespace CommonCharacter

variable {G E C : Type*} [Group G] [Fintype E] [Fintype C]
  {L : G → Matrix E E ℂ} {R : G → Matrix C C ℂ} (h : CommonCharacter L R)

theorem diagram_fst_mem_span (p : Matrix E E ℂ × Matrix C C ℂ)
    (hp : p ∈ h.diagrams.hom () ()) : p.1 ∈ Submodule.span ℂ (Set.range L) := by
  change p ∈ Submodule.span ℂ (Set.range fun g => (L g, R g)) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    exact Submodule.subset_span ⟨g, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

/-- Character transfer takes values in the action span. -/
theorem transfer_mem_span (A : Matrix C C ℂ) :
    h.transfer A ∈ Submodule.span ℂ (Set.range L) :=
  h.diagram_fst_mem_span _ (h.diagrams.project () () A).property

theorem exists_pair_of_mem_span (Y : Matrix E E ℂ)
    (hy : Y ∈ Submodule.span ℂ (Set.range L)) :
    ∃ B : Matrix C C ℂ, (Y, B) ∈ h.diagrams.hom () () := by
  induction hy using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨R g, h.member g⟩
  | zero => exact ⟨0, (h.diagrams.hom () ()).zero_mem⟩
  | add Y Z _ _ hy hz =>
    obtain ⟨B, hB⟩ := hy
    obtain ⟨C, hC⟩ := hz
    exact ⟨B + C, (h.diagrams.hom () ()).add_mem hB hC⟩
  | smul c Y _ hy =>
    obtain ⟨B, hB⟩ := hy
    exact ⟨c • B, (h.diagrams.hom () ()).smul_mem c hB⟩

/-- Generator trace tests uniquely specify transfer within the action span. -/
theorem transfer_eq_of_span_trace (A : Matrix C C ℂ) (Y : Matrix E E ℂ)
    (hy : Y ∈ Submodule.span ℂ (Set.range L))
    (ht : ∀ g, (Y * L g).trace = (A * R g).trace) : h.transfer A = Y := by
  obtain ⟨B, hB⟩ := h.exists_pair_of_mem_span Y hy
  exact h.transfer_eq_of_mem_trace A (Y, B) hB ht

end CommonCharacter

namespace MatrixAction

variable {G H I J : Type*} [Group G] [Group H] [Fintype I] [Fintype J]

/-- Tensor products preserve membership in matrix action spans. -/
theorem tensor_mem_span (M : MatrixAction G I) (N : MatrixAction H J)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A ∈ Submodule.span ℂ (Set.range M.mat))
    (hb : B ∈ Submodule.span ℂ (Set.range N.mat)) :
    A ⊗ₖ B ∈ Submodule.span ℂ (Set.range (M.tensor N).mat) := by
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨g, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨k, rfl⟩ := hb
      exact Submodule.subset_span ⟨(g, k), rfl⟩
    | zero => simpa only [Matrix.kronecker_zero] using Submodule.zero_mem (Submodule.span ℂ _)
    | add A B _ _ ha hb =>
      rw [Matrix.kronecker_add]
      exact Submodule.add_mem _ ha hb
    | smul c A _ ha =>
      rw [Matrix.kronecker_smul]
      exact Submodule.smul_mem _ c ha
  | zero => simpa only [Matrix.zero_kronecker] using Submodule.zero_mem (Submodule.span ℂ _)
  | add A B _ _ ha hb =>
    rw [Matrix.add_kronecker]
    exact Submodule.add_mem _ ha hb
  | smul c A _ ha =>
    rw [Matrix.smul_kronecker]
    exact Submodule.smul_mem _ c ha

end MatrixAction
end Wormholes
