module

public import Wormholes.PinPlusHyperplane

/-!
# Normal reflection in product collar coordinates

A linear chart taking the time basis vector to a unit normal intertwines
reflection t ↦ −t and reflection in the orthogonal hyperplane precisely when
its spatial directions are perpendicular to the normal.
-/

public section

namespace Wormholes.PinPlus

open Submodule

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : (ℝ × E) ≃ₗ[ℝ] V) (n : V) (hn : ‖n‖ = 1) (hc : c (1, 0) = n)

include hn hc in
theorem cylinder_frame_reflection (hp : ∀ v, inner ℝ n (c (0, v)) = 0) (t : ℝ) (v : E) :
    (ℝ ∙ n)ᗮ.reflection (c (t, v)) = c (-t, v) := by
  have hd (r : ℝ) : c (r, v) = r • n + c (0, v) := by
    rw [← hc, ← map_smul, ← map_add]
    simp
  have hs : (ℝ ∙ n)ᗮ.reflection (c (0, v)) = c (0, v) := by
    rw [hyperplane_apply n hn, hp, mul_zero, zero_smul, sub_zero]
  rw [hd t, hd (-t), map_add, map_smul, hs,
    reflection_orthogonalComplement_singleton_eq_neg, smul_neg, neg_smul]

include hn hc in
theorem cylinder_frame_reflection_iff :
    (∀ t : ℝ, ∀ v : E, (ℝ ∙ n)ᗮ.reflection (c (t, v)) = c (-t, v)) ↔
      ∀ v : E, inner ℝ n (c (0, v)) = 0 := by
  refine ⟨?_, cylinder_frame_reflection c n hn hc⟩
  intro h v
  apply mem_orthogonal_singleton_iff_inner_right.mp
  apply (reflection_eq_self_iff _).mp
  simpa only [neg_zero] using h 0 v

end Wormholes.PinPlus
