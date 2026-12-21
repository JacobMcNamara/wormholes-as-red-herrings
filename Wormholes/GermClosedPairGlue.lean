module

public import Wormholes.GermClosedPair
public import Mathlib.Topology.Maps.Basic

/-!
# Gluing functions and germs on a closed pair

Closedness transports neighborhood statements on fibers to nearby fibers.
Thus agreement of the two functions only near the points of the intersection
above a given point suffices to extend their germs there.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.ClosedPair

open Filter Topology
open scoped Topology

variable {D A B Q : Type*}
  [TopologicalSpace D] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
  {f : D → A} {g : D → B} {i : A → Q} {j : B → Q}
  (h : ClosedPair f g i j)

include h

theorem eventually_iff (q : Q) (p : Q → Prop) :
    (∀ᶠ z in 𝓝 q, p z) ↔
      (∀ x, i x = q → ∀ᶠ y in 𝓝 x, p (i y)) ∧
      (∀ x, j x = q → ∀ᶠ y in 𝓝 x, p (j y)) := by
  constructor
  · rintro hp
    constructor
    · rintro x rfl
      exact (h.left.continuous.tendsto x).eventually hp
    · rintro x rfl
      exact (h.right.continuous.tendsto x).eventually hp
  · rintro ⟨hl,hr⟩
    filter_upwards [h.left.isClosedMap.eventually_nhds_fiber q hl,
      h.right.isClosedMap.eventually_nhds_fiber q hr] with z h₁ h₂
    rcases h.cover z with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact h₁ x rfl
    · exact h₂ x rfl

/-- Use the left value on the intersection. Wherever the values agree,
this also gives the right value. -/
private theorem prefer_left {T : Type*} (a : A → T) (b : B → T) :
    ∃ c : Q → T, (∀ x, c (i x) = a x) ∧
      (∀ y, (∀ d, g d = y → a (f d) = b (g d)) → c (j y) = b y) := by
  have H (q : Q) : ∃ t : T, (∀ x, i x = q → t = a x) ∧
      (∀ y, j y = q → (∀ d, g d = y → a (f d) = b (g d)) → t = b y) := by
    by_cases hl : ∃ x, i x = q
    · obtain ⟨x,rfl⟩ := hl
      refine ⟨a x, fun x' hx => congrArg a (h.left.injective hx.symm), ?_⟩
      intro y hy he
      obtain ⟨d,hd,hg⟩ := h.meet x y hy.symm
      exact (congrArg a hd.symm).trans ((he d hg).trans (congrArg b hg))
    · obtain ⟨y,rfl⟩ := (h.cover q).resolve_left hl
      exact ⟨b y,fun x hx => (hl ⟨x,hx⟩).elim,
        fun y' hy _ => congrArg b (h.right.injective hy.symm)⟩
  exact ⟨fun q => (H q).choose, fun x => (H (i x)).choose_spec.1 x rfl,
    fun y => (H (j y)).choose_spec.2 y rfl⟩

theorem glue {T : Type*} (a : A → T) (b : B → T) (he : ∀ d, a (f d) = b (g d)) :
    ∃! c : Q → T, (∀ x, c (i x) = a x) ∧ (∀ x, c (j x) = b x) := by
  obtain ⟨c,hl,hr⟩ := h.prefer_left a b
  have hb (y : B) : c (j y) = b y := hr y fun d _ => he d
  refine ⟨c,⟨hl,hb⟩,?_⟩
  rintro c' ⟨hl',hr'⟩
  funext q
  rcases h.cover q with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact (hl' x).trans (hl x).symm
  · exact (hr' y).trans (hb y).symm

theorem glue_near {T : Type*} (q : Q) (a : A → T) (b : B → T)
    (he : ∀ d, i (f d) = q → ∀ᶠ z in 𝓝 d, a (f z) = b (g z)) :
    ∃ c : Q → T, (∀ x, i x = q → ∀ᶠ y in 𝓝 x, c (i y) = a y) ∧
      (∀ x, j x = q → ∀ᶠ y in 𝓝 x, c (j y) = b y) := by
  obtain ⟨c,hl,hr⟩ := h.prefer_left a b
  refine ⟨c,fun _ _ => Eventually.of_forall hl,?_⟩
  intro x hx
  have H (d : D) (hd : g d = x) : ∀ᶠ z in 𝓝 d, a (f z) = b (g z) :=
    he d (by rw [h.comm, hd, hx])
  exact (h.second.isClosedMap.eventually_nhds_fiber x H).mono hr

end Wormholes.Spatial.Germ.ClosedPair
