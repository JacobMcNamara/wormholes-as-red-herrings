module

public import Wormholes.IntervalConfluence

/-!
# Orientation independence of finite seam families
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*} {p : IntervalGluingData α} {L M : List (SignedEndpointPair α)} {S : Finset (SignedEndpointPair α)}

/-- Selectively reversing seams preserves compatibility. -/
theorem Batch.map_flip (h : p.Batch L) (f : SignedEndpointPair α → SignedEndpointPair α)
    (hf : ∀ s ∈ L, f s = s ∨ f s = s.flip) : p.Batch (L.map f) where
  valid := h.valid
  active := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    rcases hf s hs with he | he
    · rw [he]; exact h.active s hs
    · rw [he]; exact (h.active s hs).flip
  separated := by
    rw [List.pairwise_map]
    refine h.separated.imp_of_mem fun {s t} hs ht hd => ?_
    rcases hf s hs with he | he <;> rcases hf t ht with hk | hk
    · rw [he,hk]; exact hd
    · rw [he,hk]; exact hd.flip_right
    · rw [he,hk]; exact hd.flip_left
    · rw [he,hk]; exact hd.flip_left.flip_right

theorem Batch.flip (h : p.Batch L) : p.Batch (L.map SignedEndpointPair.flip) :=
  h.map_flip SignedEndpointPair.flip (fun _ _ => Or.inr rfl)

/-- Any elementwise choice of the two seam orientations gives the same run. -/
theorem run_congr_flip (h : p.Batch L)
    (e : List.Forall₂ (fun s t : SignedEndpointPair α => t = s ∨ t = s.flip) L M) :
    p.run L = p.run M := by
  induction e generalizing p with
  | nil => rfl
  | @cons s t L M he _ ih =>
    simp only [run_cons]
    rcases he with rfl | rfl
    · exact ih h.after
    · rw [sew_flip h.valid h.can]
      exact ih h.after

theorem run_flip (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) (h : p.Batch L) :
    p.run (L.map SignedEndpointPair.flip) = p.run L := by
  apply (run_congr_flip h ?_).symm
  simp only [List.forall₂_map_right_iff, List.forall₂_same, or_true, implies_true]

private theorem image_mem_map (S : Finset (SignedEndpointPair α)) (f : SignedEndpointPair α → SignedEndpointPair α)
    (s : SignedEndpointPair α) : s ∈ S.image f ↔ s ∈ S.toList.map f := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

/-- Readiness is independent of the orientation chosen for each seam. -/
theorem Ready.map_flip (h : p.Ready S) (f : SignedEndpointPair α → SignedEndpointPair α)
    (hf : ∀ s ∈ S, f s = s ∨ f s = s.flip) : p.Ready (S.image f) :=
  ready_of_batch (Batch.map_flip h f (fun s hs => hf s (Finset.mem_toList.mp hs)))
    (image_mem_map S f)

theorem Ready.flip (h : p.Ready S) : p.Ready (S.image SignedEndpointPair.flip) :=
  h.map_flip SignedEndpointPair.flip (fun _ _ => Or.inr rfl)

/-- Reversing any selected seams does not change a ready finite gluing. -/
theorem glue_congr_flip (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (h : p.Ready S)
    (f : SignedEndpointPair α → SignedEndpointPair α) (hf : ∀ s ∈ S, f s = s ∨ f s = s.flip) :
    p.glue (S.image f) = p.glue S := by
  have hb := Batch.map_flip h f (fun s hs => hf s (Finset.mem_toList.mp hs))
  rw [glue_eq_run hb (image_mem_map S f)]
  change p.run (S.toList.map f) = p.run S.toList
  apply (run_congr_flip h ?_).symm
  simp only [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun s hs => hf s (Finset.mem_toList.mp hs)

theorem glue_flip (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (h : p.Ready S) :
    p.glue (S.image SignedEndpointPair.flip) = p.glue S :=
  glue_congr_flip p S h SignedEndpointPair.flip (fun _ _ => Or.inr rfl)

end Wormholes.PinPair.IntervalGluingData
