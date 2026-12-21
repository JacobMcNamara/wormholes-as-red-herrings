module

public import Wormholes.IntervalReflect
public import Wormholes.IntervalInsert

/-!
# Closing a matching against its reflection

At an unsewn point, the two copies remain unchanged until its partner
has been sewn. They then form an interval of weights one and minus one.
Thus every circle created by the remaining seam is antiperiodic.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram.Norm

open scoped Classical
variable {α : Type*}

def cross (x : α) : SignedEndpointPair (α ⊕ α) := ⟨.inl x, .inr x, 1⟩

def stage (p : IntervalDiagram α) (S : Finset α) : IntervalGluingData (α ⊕ α) :=
  (p.gluingData.sum p.gluingData.reflect).glue (S.image cross)

theorem ready (p : IntervalDiagram α) (S : Finset α) :
    (p.gluingData.sum p.gluingData.reflect).Ready (S.image cross) := by
  apply IntervalGluingData.ready_of (p.valid.sum p.valid.reflect)
  · intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Sum.inl_ne_inr, fun h => p.full x (Sum.inl.inj h),
      fun h => p.full x (Sum.inr.inj h)⟩
  · intro s hs t ht hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    have hxy : x ≠ y := fun he => hn (congrArg cross he)
    simp [cross, SignedEndpointPair.Sep, SignedEndpointPair.Away, hxy.symm]

theorem step (p : IntervalDiagram α) (S : Finset α) (b : α) (hb : b ∉ S) :
    stage p (insert b S) = (stage p S).sew (cross b) := by
  have hr := ready p (insert b S)
  rw [Finset.image_insert] at hr
  unfold stage
  rw [Finset.image_insert, IntervalGluingData.glue_insert hr]
  rintro hm
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
  exact hb ((Sum.inl.inj (congrArg SignedEndpointPair.leftEndpoint he)) ▸ ha)

structure State (p : IntervalDiagram α) (S : Finset α) (q : IntervalGluingData (α ⊕ α)) : Prop where
  left_mate : ∀ x, x ∉ S → q.mate (.inl x) =
    if p.gluingData.mate x ∈ S then .inr x else .inl (p.gluingData.mate x)
  right_mate : ∀ x, x ∉ S → q.mate (.inr x) =
    if p.gluingData.mate x ∈ S then .inl x else .inr (p.gluingData.mate x)
  left_w : ∀ x, x ∉ S → q.weight (.inl x) =
    if p.gluingData.mate x ∈ S then 1 else p.gluingData.weight x
  right_w : ∀ x, x ∉ S → q.weight (.inr x) =
    if p.gluingData.mate x ∈ S then -1 else -p.gluingData.weight x

theorem State.step {p : IntervalDiagram α} {S : Finset α} {q : IntervalGluingData (α ⊕ α)}
    (h : State p S q) (b : α) (hb : b ∉ S) :
    State p (insert b S) (q.sew (cross b)) := by
  have common (x : α) (hx : x ∉ insert b S) : x ≠ b ∧ x ∉ S := by simpa using hx
  have partner (x : α) (hx : x ∉ S) (he : p.gluingData.mate x = b) :
      p.gluingData.mate b = x ∧ p.gluingData.mate b ∉ S := ⟨p.valid.symm he, (p.valid.symm he) ▸ hx⟩
  constructor
  · intro x hx
    obtain ⟨hxb, hxs⟩ := common x hx
    by_cases he : p.gluingData.mate x = b
    · obtain ⟨hm, hn⟩ := partner x hxs he
      simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs,
        h.right_mate b hb, he, hb, hm, hxs]
    · by_cases hm : p.gluingData.mate x ∈ S
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs, hm]
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs, hm, he]
  · intro x hx
    obtain ⟨hxb, hxs⟩ := common x hx
    by_cases he : p.gluingData.mate x = b
    · obtain ⟨hm, hn⟩ := partner x hxs he
      simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs,
        h.left_mate b hb, he, hb, hm, hxs]
    · by_cases hm : p.gluingData.mate x ∈ S
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs, hm]
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs, hm, he]
  · intro x hx
    obtain ⟨hxb, hxs⟩ := common x hx
    by_cases he : p.gluingData.mate x = b
    · obtain ⟨hm, hn⟩ := partner x hxs he
      have hw : p.gluingData.weight b = -p.gluingData.weight x := he ▸ p.valid.rev x (p.full x)
      simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs,
        h.left_w x hxs, h.right_w b hb, he, hb, hm, hxs, hw, Int.units_mul_self]
    · by_cases hm : p.gluingData.mate x ∈ S
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs, h.left_w x hxs, hm]
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.left_mate x hxs, h.left_w x hxs,
          hm, he]
  · intro x hx
    obtain ⟨hxb, hxs⟩ := common x hx
    by_cases he : p.gluingData.mate x = b
    · obtain ⟨hm, hn⟩ := partner x hxs he
      have hw : p.gluingData.weight b = -p.gluingData.weight x := he ▸ p.valid.rev x (p.full x)
      simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs,
        h.right_w x hxs, h.left_w b hb, he, hb, hm, hxs, hw, Int.units_mul_self]
    · by_cases hm : p.gluingData.mate x ∈ S
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs, h.right_w x hxs,
          hm]
      · simp [IntervalGluingData.sew, cross, SignedEndpointPair.Away, hxb, h.right_mate x hxs, h.right_w x hxs,
          hm, he]

theorem State.partitionSign_step {p : IntervalDiagram α} {S : Finset α} {q : IntervalGluingData (α ⊕ α)}
    (h : State p S q) (b : α) (hb : b ∉ S) :
    (q.sew (cross b)).closed.partitionSign = q.closed.partitionSign := by
  by_cases hm : p.gluingData.mate b ∈ S
  · simp [IntervalGluingData.sew, IntervalGluingData.extra, cross, h.left_mate b hb, h.right_w b hb, hm]
  · simp [IntervalGluingData.sew, IntervalGluingData.extra, cross, h.left_mate b hb, hm]

theorem state_partitionSign (p : IntervalDiagram α) (S : Finset α) :
    State p S (stage p S) ∧ (stage p S).closed.partitionSign = p.gluingData.closed.partitionSign ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · constructor <;> intro x hx <;>
        simp [stage, IntervalGluingData.reflect_weight_active p.gluingData x (p.full x)]
    · simp [stage, pow_two]
  | @insert b S hb ih =>
    rw [step p S b hb]
    exact ⟨ih.1.step b hb, (ih.1.partitionSign_step b hb).trans ih.2⟩

theorem partitionSign (p : IntervalDiagram α) (S : Finset α) :
    (stage p S).closed.partitionSign = p.gluingData.closed.partitionSign ^ 2 := (state_partitionSign p S).2

end Wormholes.PinPair.IntervalDiagram.Norm
