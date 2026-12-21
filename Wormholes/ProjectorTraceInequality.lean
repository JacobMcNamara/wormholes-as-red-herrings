module
public import Wormholes.Projectors

/-!
# Finite Hilbert projections have a trace gap

A projection represented by a Hilbert arrow a has squared Hilbert norm
at least one when it is nonzero. A proper projection cut decreases the
squared norm of the remaining projection by at least one. This gives a
minimal projection by induction, without an assumed semifinite trace.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)


theorem projector_norm_one_le {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁) (hne : leftFamily₁ ≠ 0)
      {a : bordisms.HSHom partitionFunction A A}
    (ha : regularL partitionFunction traceFolds a = leftFamily₁) : 1 ≤ ‖a‖ := by
  by_contra! h
  apply hne
  funext X
  ext x
  by_contra hn
  change leftFamily₁ X x ≠ 0 at hn
  have hi : ‖leftFamily₁ X‖ ≤ ‖a‖ := ha ▸ left_norm_le partitionFunction traceFolds X a
  have hw := (leftFamily₁ X).le_of_opNorm_le hi (leftFamily₁ X x)
  rw [hp.idem] at hw
  exact (not_lt.mpr hw) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)

theorem projector_subvector {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
    (hq : IsProjector partitionFunction traceFolds leftFamily₂)
    (h : Under leftFamily₂ leftFamily₁) (hp : IsProjector partitionFunction traceFolds leftFamily₁)
    {a : bordisms.HSHom partitionFunction A A} (ha : regularL partitionFunction traceFolds a = leftFamily₁) :
    regularL partitionFunction traceFolds (leftFamily₂ A a) = leftFamily₂ := by
  rw [multiplier_regularL_family partitionFunction traceFolds hq.mem, ha]
  funext X
  exact ContinuousLinearMap.ext (h.reverse hq hp X)

theorem projector_trace_gap {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁) (hq : IsProjector partitionFunction traceFolds
      leftFamily₂) (h : Under leftFamily₂ leftFamily₁) (hn : leftFamily₂ ≠ 0)
    {a : bordisms.HSHom partitionFunction A A} (ha : regularL partitionFunction traceFolds a = leftFamily₁) :
    ‖a - leftFamily₂ A a‖ ^ 2 + 1 ≤ ‖a‖ ^ 2 := by
  have hb := projector_norm_one_le partitionFunction traceFolds hq hn (projector_subvector partitionFunction
    traceFolds hq h hp ha)
  have ho : inner ℂ (leftFamily₂ A a) (a - leftFamily₂ A a) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hq.self, map_sub, hq.idem, sub_self,
      inner_zero_right]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [add_sub_cancel] at he
  nlinarith [sq_nonneg (‖leftFamily₂ A a‖ - 1)]

theorem minimal_under_of_trace_le (n : ℕ) {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁) (hn : leftFamily₁ ≠ 0)
    {a : bordisms.HSHom partitionFunction A A} (ha : regularL partitionFunction traceFolds a = leftFamily₁)
      (hb : ‖a‖ ^ 2 ≤ n) :
    ∃ q, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily₁ := by
  induction n generalizing leftFamily₁ a with
  | zero =>
    have := projector_norm_one_le partitionFunction traceFolds hp hn ha
    norm_num at hb
    norm_num [hb] at this
  | succ n ih =>
    by_cases hm : MinimalProjector partitionFunction traceFolds leftFamily₁
    · exact ⟨leftFamily₁, hm, hp.under_self⟩
    have hm' : ¬∀ q, IsProjector partitionFunction traceFolds q → Under q leftFamily₁ → q ≠ 0 → q =
      leftFamily₁ :=
      fun H => hm ⟨hp, hn, H⟩
    push Not at hm'
    obtain ⟨q, hq, h, hne, hne'⟩ := hm'
    have he : regularL partitionFunction traceFolds (a - q A a) = leftFamily₁ - q := by
      calc
        _ = regularL partitionFunction traceFolds a - regularL partitionFunction traceFolds (q A a) := by
          funext X
          simp only [regularL, map_sub, Pi.sub_apply]
        _ = leftFamily₁ - q := by rw [ha, projector_subvector partitionFunction traceFolds hq h hp ha]
    have hgap := projector_trace_gap partitionFunction traceFolds hp hq h hne ha
    have hbound : ‖a - q A a‖ ^ 2 ≤ n := by
      push_cast at hb
      linarith
    obtain ⟨r, hr, hrs⟩ := ih (hp.sub hq h) (sub_ne_zero.mpr (Ne.symm hne')) he hbound
    exact ⟨r, hr, hrs.trans (h.sub_under hp)⟩

theorem exists_minimalProjector_le_of_hs {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁)
    (hn : leftFamily₁ ≠ 0) {a : bordisms.HSHom partitionFunction A A}
      (ha : regularL partitionFunction traceFolds a = leftFamily₁) :
    ∃ q, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily₁ := by
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖a‖ ^ 2)
  exact minimal_under_of_trace_le partitionFunction traceFolds n hp hn ha hn'.le

end Wormholes.TracePairingData
