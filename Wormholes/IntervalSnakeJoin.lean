module

public import Wormholes.IntervalSnakePath

/-!
# Contracting one three-seam path for each boundary point
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel IntervalDiagram

namespace Snake
variable [Finite α] {p : IntervalGluingData (Space α)} {w : α → ℤˣ}

theorem sub_ready (hp : p.Ready (joins α (LeftAssociatedTriple α) α)) (S : Finset α) :
    p.Ready (seams S) := by
  rw [← seams_all] at hp
  apply hp.mono
  intro s hs
  obtain ⟨i,_,hi⟩ := (mem_seams _ _).mp hs
  exact (mem_seams _ _).mpr ⟨i,mem_points _,hi⟩

theorem glue_step (hp : p.Ready (joins α (LeftAssociatedTriple α) α)) {S : Finset α} {i : α}
    (h : Along p i (w i)) (hi : i ∉ S) :
    (p.glue (seams (insert i S))).Edge (src i) (dst i) 1 ∧
      (p.glue (seams (insert i S))).closed = (p.glue (seams S)).closed := by
  have he := sub_ready hp (insert i S)
  rw [seams_insert] at he ⊢
  have hr := he.after (disjoint hi)
  have hmem (s) : s ∈ cuts i ↔ s ∈ (cuts i).toFinset := List.mem_toFinset.symm
  have hb : (p.glue (seams S)).Batch (cuts i) :=
    IntervalGluingData.Batch.perm hr ((List.perm_ext_iff_of_nodup
      (cuts i).toFinset.nodup_toList (cuts_nodup i)).mpr
        (fun s => Finset.mem_toList.trans (hmem s).symm))
  rw [IntervalGluingData.glue_disjoint he (disjoint hi), ← hr.run_eq_glue (cuts_nodup i) hmem]
  exact (h.after hi).run hb

theorem closed_all (hp : p.Ready (joins α (LeftAssociatedTriple α) α))
    (h : ∀ i, Along p i (w i)) (S : Finset α) :
    (p.glue (seams S)).closed = p.closed := by
  induction S using Finset.induction_on with
  | empty => simp [seams]
  | @insert i S hi ih => exact (glue_step hp (h i) hi).2.trans ih

theorem glued (hp : p.Ready (joins α (LeftAssociatedTriple α) α)) (h : ∀ i, Along p i (w i)) :
    (∀ i, (p.glue (joins α (LeftAssociatedTriple α) α)).Edge (src i) (dst i) 1) ∧
      (p.glue (joins α (LeftAssociatedTriple α) α)).closed = p.closed := by
  rw [← seams_all]
  refine ⟨fun i => ?_,closed_all hp h _⟩
  have he := (glue_step hp (h i) (Finset.notMem_erase i (points α))).1
  rwa [Finset.insert_erase (mem_points _)] at he

end Snake

end Wormholes.PinPair
