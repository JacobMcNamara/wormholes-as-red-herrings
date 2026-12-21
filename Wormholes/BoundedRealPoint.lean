module

public import Wormholes.TotalCone
public import Wormholes.ConeBounds
public import Wormholes.ConeCharacter
public import Wormholes.CoordinateRing

/-!
# Real zeros for systems with bounded coordinates

If the residue classes of the coordinates have square at most one, with
a sum-of-squares witness in the coordinate ring, the existence of a real
zero is equivalent to the absence of a sum-of-squares certificate of
inconsistency. The set of variables and the ideal can be infinite.
-/

@[expose] public noncomputable section

namespace Wormholes

theorem sumSq_mem_total {A : Type*} [CommRing A] (P : Subsemiring A)
    (ht : ∀ x : A, x ∈ P ∨ -x ∈ P) {a : A} (ha : IsSumSq a) : a ∈ P := by
  induction ha with
  | zero => exact P.zero_mem
  | @sq_add b s hs ih => exact P.add_mem (cone_square P ht b) ih

theorem sumSq_map_nonneg {A : Type*} [CommRing A] (f : A →+* ℝ)
    {a : A} (ha : IsSumSq a) : 0 ≤ f a := by
  induction ha with
  | zero => rw [map_zero]
  | @sq_add b s hs ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

theorem real_point_iff_no_certificate {I : Type*} (J : Ideal (MvPolynomial I ℝ))
    (hb : ∀ i, IsSumSq (1 - residueVar J i * residueVar J i)) :
    (∃ v : I → ℝ, ∀ p ∈ J, MvPolynomial.eval v p = 0) ↔
      ¬ ∃ s : MvPolynomial I ℝ, IsSumSq s ∧ 1 + s ∈ J := by
  rw [← residue_point_iff, ← residue_negative_iff]
  constructor
  · rintro ⟨φ⟩ h
    have hneg := sumSq_map_nonneg φ.toRingHom h
    rw [map_neg, map_one] at hneg
    exact (neg_lt_zero.mpr one_pos).not_ge hneg
  · intro h
    obtain ⟨P,hn,ht⟩ := exists_total_cone h
    exact exists_cone_character P hn ht
      (cone_bounds P ht (residueVar J) (residue_adjoin J)
        (fun i => sumSq_mem_total P ht (hb i)))

end Wormholes
