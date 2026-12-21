module

public import Mathlib

/-!
# Extending sums of squares to a total cone

Choose a maximal proper preordering by Zorn's lemma. Adjoining either
sign of an element amounts to adjoining all expressions `p + x * q`.
If both extensions contain `-1`, their two representations give `-1`
already in the original preordering. Hence a maximal preordering is total.
-/

@[expose] public noncomputable section

namespace Wormholes

private def coneAdjoin {A : Type*} [CommRing A] (P : Subsemiring A) (x : A)
    (hx : x * x ∈ P) : Subsemiring A where
  carrier := {z | ∃ p ∈ P, ∃ q ∈ P, z = p + x * q}
  zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
  one_mem' := ⟨1, P.one_mem, 0, P.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨r, hr, s, hs, rfl⟩
    exact ⟨p + r, P.add_mem hp hr, q + s, P.add_mem hq hs, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨r, hr, s, hs, rfl⟩
    refine ⟨p * r + (x * x) * (q * s),
      P.add_mem (P.mul_mem hp hr) (P.mul_mem hx (P.mul_mem hq hs)),
      p * s + q * r, P.add_mem (P.mul_mem hp hs) (P.mul_mem hq hr), ?_⟩
    ring

private theorem le_coneAdjoin {A : Type*} [CommRing A] (P : Subsemiring A) (x : A)
    (hx : x * x ∈ P) : P ≤ coneAdjoin P x hx := by
  intro p hp
  exact ⟨p, hp, 0, P.zero_mem, by simp⟩

private theorem mem_coneAdjoin {A : Type*} [CommRing A] (P : Subsemiring A) (x : A)
    (hx : x * x ∈ P) : x ∈ coneAdjoin P x hx :=
  ⟨0, P.zero_mem, 1, P.one_mem, by simp⟩

private theorem maximal_preordering_total {A : Type*} [CommRing A]
    (P : Subsemiring A) (hP : P.IsPreordering)
    (hmax : ∀ Q : Subsemiring A, Q.IsPreordering → P ≤ Q → Q ≤ P) :
    ∀ x : A, x ∈ P ∨ -x ∈ P := by
  intro x
  by_contra hn
  push Not at hn
  have hfail (a : A) (ha : a ∉ P) : -1 ∈ coneAdjoin P a (hP.mul_self_mem a) := by
    by_contra hproper
    have hle := le_coneAdjoin P a (hP.mul_self_mem a)
    have hpre : (coneAdjoin P a (hP.mul_self_mem a)).IsPreordering :=
      .of_sumSq_le (hP.sumSq_le.trans hle) hproper
    exact ha (hmax _ hpre hle (mem_coneAdjoin P a (hP.mul_self_mem a)))
  obtain ⟨p, hp, q, hq, hpq⟩ := hfail x hn.1
  obtain ⟨r, hr, s, hs, hrs⟩ := hfail (-x) hn.2
  have he : (-1 : A) = p + r + p * r + (x * x) * (q * s) := by
    linear_combination (1 + r) * hpq - x * q * hrs
  apply hP.neg_one_notMem
  rw [he]
  exact P.add_mem (P.add_mem (P.add_mem hp hr) (P.mul_mem hp hr))
    (P.mul_mem (hP.mul_self_mem x) (P.mul_mem hq hs))

/-- If `-1` is not a sum of squares in a commutative ring, there is a
subsemiring excluding `-1` and containing at least one sign of every element. -/
theorem exists_total_cone {A : Type*} [CommRing A] (h : ¬ IsSumSq (-1 : A)) :
    ∃ P : Subsemiring A, (-1 : A) ∉ P ∧ ∀ x : A, x ∈ P ∨ -x ∈ P := by
  classical
  have hbase : (Subsemiring.sumSq A).IsPreordering :=
    .of_sumSq_le le_rfl (by simpa only [Subsemiring.mem_sumSq] using h)
  obtain ⟨P, hP, hmax⟩ := zorn_le₀ {P : Subsemiring A | P.IsPreordering} (by
    intro c hcs hc
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨Subsemiring.sumSq A, hbase, fun _ hz => False.elim hz⟩
    · obtain ⟨Q, hQc⟩ := hcne
      refine ⟨sSup c, ?_, fun Q hQ => le_sSup hQ⟩
      apply Subsemiring.IsPreordering.of_sumSq_le
        ((hcs hQc).sumSq_le.trans (le_sSup hQc))
      intro hneg
      obtain ⟨Q, hQ, hnegQ⟩ :=
        (Subsemiring.mem_sSup_of_directedOn ⟨Q, hQc⟩ hc.directedOn).mp hneg
      exact (hcs hQ).neg_one_notMem hnegQ)
  exact ⟨P, hP.neg_one_notMem, maximal_preordering_total P hP hmax⟩

end Wormholes
