module

public import Wormholes.IntervalPermutedPairs

/-!
# Isolating two seams of a permutation

After gluing the seams away from two chosen inputs, the original
permutation and its right translate by a transposition have the same
partial diagram. Their final two gluings differ by exchange of targets.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open scoped Classical

variable {ι α : Type*} [Finite α]

theorem permJoins_insert (ι : Type*) (σ : Equiv.Perm α) (x y : α) (h : x ≠ y) :
    permJoins ι σ = insert (permSeam ι σ y) (insert (permSeam ι σ x) (exceptTwo ι σ x y)) := by
  unfold permJoins exceptTwo
  rw [← Finset.image_insert, ← Finset.image_insert, Finset.insert_comm,
    Finset.insert_erase (Finset.mem_erase.mpr ⟨h.symm, mem_points y⟩),
    Finset.insert_erase (mem_points x)]

/-- The transposition acts trivially on every remaining source point. -/
theorem exceptTwo_swap (ι : Type*) (σ : Equiv.Perm α) (x y : α) :
    exceptTwo ι (σ * Equiv.swap x y) x y = exceptTwo ι σ x y := by
  unfold exceptTwo
  apply Finset.image_congr
  intro z hz
  have hzy := Finset.mem_erase.mp hz
  have hzx := Finset.mem_erase.mp hzy.2
  simp only [permSeam, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx.1 hzy.1]

variable (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι))) (σ : Equiv.Perm α) (x y : α)

theorem perm_split (h : x ≠ y) :
    p.gluingData.glue (permJoins ι σ) =
      ((p.gluingData.glue (exceptTwo ι σ x y)).sew (permSeam ι σ x)).sew (permSeam ι σ y) := by
  have hi := permSeam_injective ι σ
  have hx : permSeam ι σ x ∉ exceptTwo ι σ x y := by
    simp [exceptTwo, Finset.mem_image, hi.eq_iff]
  have hy : permSeam ι σ y ∉ insert (permSeam ι σ x) (exceptTwo ι σ x y) := by
    simp [exceptTwo, Finset.mem_image, hi.eq_iff, h.symm]
  have hr := perm_ready p σ
  rw [permJoins_insert ι σ x y h] at hr ⊢
  rw [IntervalGluingData.glue_insert hr hy, IntervalGluingData.glue_insert (hr.mono (Finset.subset_insert _ _)) hx]

theorem perm_split_swap (h : x ≠ y) :
    p.gluingData.glue (permJoins ι (σ * Equiv.swap x y)) =
      ((p.gluingData.glue (exceptTwo ι σ x y)).sew ⟨.inl (.inr x), .inr (.inl (σ y)), 1⟩).sew
        ⟨.inl (.inr y), .inr (.inl (σ x)), 1⟩ := by
  rw [perm_split p _ x y h, exceptTwo_swap]
  simp only [permSeam, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

end Wormholes.PinPair.IntervalDiagram
