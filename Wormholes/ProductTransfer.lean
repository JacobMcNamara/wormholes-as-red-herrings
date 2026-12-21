module

public import Wormholes.ProductCharacter
public import Wormholes.CharacterTransfer

/-!
# Transfer of product matrices

The character transfer of a product matrix is the product of its individual
transfers. The proof uses membership in the generated diagram spaces and
uniqueness of their trace pairings.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

variable {I : Type*} [Fintype I] {E : I → Type*}

/-- Expanding a product of finite linear combinations gives a finite linear
combination of product matrices. -/
theorem piMatrix_sum_smul {J : I → Type*} [∀ i, Fintype (J i)]
    (c : ∀ i, J i → ℂ) (M : ∀ i, J i → Matrix (E i) (E i) ℂ) :
    piMatrix (fun i => ∑ j, c i j • M i j) =
      ∑ f : ∀ i, J i, (∏ i, c i (f i)) • piMatrix (fun i => M i (f i)) := by
  ext x y
  simp only [piMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

end Wormholes

namespace Wormholes.CommonCharacter

/-- Generator trace tests determine the first coordinate of the projected pair. -/
theorem transfer_eq_of_mem_trace {G E C : Type*} [Group G] [Fintype E] [Fintype C]
    {L : G → Matrix E E ℂ} {R : G → Matrix C C ℂ}
    (h : CommonCharacter L R) (M : Matrix C C ℂ)
    (a : Matrix E E ℂ × Matrix C C ℂ) (ha : a ∈ h.diagrams.hom () ())
    (ht : ∀ g, (a.1 * L g).trace = (M * R g).trace) : h.transfer M = a.1 := by
  have he : (h.diagrams.project () () M).val = a := by
    apply h.diagrams.ext_trace _ a (h.diagrams.project () () M).property ha
    intro d hd
    change d ∈ Submodule.span ℂ (Set.range (fun g => (L g, R g))) at hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨g, rfl⟩ := hd
      rw [h.diagrams.project_trace () () M _ (h.member g)]
      exact (ht g).symm
    | zero => simp
    | add d e hd he id ie =>
      simp only [Prod.fst_add, Matrix.mul_add, Matrix.trace_add, id, ie]
    | smul c d hd ih =>
      simp only [Prod.smul_fst, Matrix.mul_smul, Matrix.trace_smul, ih]
  exact congrArg Prod.fst he

variable {I : Type*} [Fintype I] {E C G : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [∀ i, Group (G i)]
  {L : ∀ i, G i → Matrix (E i) (E i) ℂ}
  {R : ∀ i, G i → Matrix (C i) (C i) ℂ}

/-- Products of paired diagrams lie in the product representation's diagram space. -/
theorem pi_pair_mem (h : ∀ i, CommonCharacter (L i) (R i))
    (a : ∀ i, Matrix (E i) (E i) ℂ × Matrix (C i) (C i) ℂ)
    (ha : ∀ i, a i ∈ (h i).diagrams.hom () ()) :
    (piMatrix (fun i => (a i).1), piMatrix (fun i => (a i).2)) ∈
      (CommonCharacter.pi h).diagrams.hom () () := by
  have hrep (i : I) : ∃ c : G i →₀ ℂ,
      c.sum (fun g z => z • (L i g, R i g)) = a i :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (ha i)
  choose c hc using hrep
  have hs (i : I) : (∑ g : (c i).support, c i g • (L i g, R i g)) = a i := by
    exact (Finset.sum_coe_sort (c i).support
      (fun g => c i g • (L i g, R i g))).trans (hc i)
  have hexpand :
      (piMatrix (fun i => (a i).1), piMatrix (fun i => (a i).2)) =
        ∑ f : ∀ i, (c i).support, (∏ i, c i (f i)) •
          (piMatrix (fun i => L i (f i)), piMatrix (fun i => R i (f i))) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst]
      rw [← piMatrix_sum_smul (fun i (g : (c i).support) => c i g) (fun i g => L i g)]
      congr 1
      funext i
      simpa only [Prod.fst_sum, Prod.smul_fst] using (congrArg Prod.fst (hs i)).symm
    · simp only [Prod.snd_sum, Prod.smul_snd]
      rw [← piMatrix_sum_smul (fun i (g : (c i).support) => c i g) (fun i g => R i g)]
      congr 1
      funext i
      simpa only [Prod.snd_sum, Prod.smul_snd] using (congrArg Prod.snd (hs i)).symm
  rw [hexpand]
  apply Submodule.sum_mem
  intro f _
  exact Submodule.smul_mem _ _ ((CommonCharacter.pi h).member (fun i => (f i).val))

set_option maxHeartbeats 800000 in
theorem pi_transfer_of_mem (h : ∀ i, CommonCharacter (L i) (R i))
    (M : ∀ i, Matrix (C i) (C i) ℂ)
    (hm : (piMatrix (fun i => (h i).transfer (M i)),
        piMatrix (fun i => ((h i).diagrams.project () () (M i)).val.2)) ∈
      (CommonCharacter.pi h).diagrams.hom () ()) :
    (CommonCharacter.pi h).transfer (piMatrix M) =
      piMatrix (fun i => (h i).transfer (M i)) := by
  apply transfer_eq_of_mem_trace (CommonCharacter.pi h) (piMatrix M) _ hm
  intro g
  change (piMatrix (fun i => (h i).transfer (M i)) *
      piMatrix (fun i => L i (g i))).trace =
    (piMatrix M * piMatrix (fun i => R i (g i))).trace
  rw [← piMatrix_mul, ← piMatrix_mul, piMatrix_trace, piMatrix_trace]
  apply Finset.prod_congr rfl
  intro i _
  exact (h i).diagrams.project_trace () () (M i)
    (L i (g i), R i (g i)) ((h i).member (g i))

set_option maxHeartbeats 800000 in
/-- Character transfer commutes with finite products of matrices. -/
theorem pi_transfer (h : ∀ i, CommonCharacter (L i) (R i))
    (M : ∀ i, Matrix (C i) (C i) ℂ) :
    (CommonCharacter.pi h).transfer (piMatrix M) =
      piMatrix (fun i => (h i).transfer (M i)) := by
  apply pi_transfer_of_mem h M
  exact pi_pair_mem h (fun i => ((h i).diagrams.project () () (M i)).val)
    (fun i => ((h i).diagrams.project () () (M i)).property)

end Wormholes.CommonCharacter
