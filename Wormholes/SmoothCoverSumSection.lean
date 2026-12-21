module

public import Wormholes.SmoothLoopTransportBase

/-!
# Sections over components of a disjoint union

A section of a disjoint union map over either component takes values
in the corresponding component of its source. Removing or inserting
the sum constructor preserves continuity.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {E M E' M' : Type*}
  [TopologicalSpace E] [TopologicalSpace M]
  [TopologicalSpace E'] [TopologicalSpace M']
  {π : E → M} {π' : E' → M'}

/-- Sections over the left component of a sum are precisely sections
of the left map. The maps themselves need not be continuous. -/
theorem hasSection_sum_inl_iff (S : Set M) :
    HasSection (Sum.map π π') (Sum.inl '' S) ↔ HasSection π S := by
  constructor
  · rintro ⟨f, hf⟩
    let ι : C(S, (Sum.inl : M → M ⊕ M') '' S) :=
      ⟨fun x => ⟨Sum.inl x.val, ⟨x.val, x.property, rfl⟩⟩,
        (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
    let q : C(S, E ⊕ E') := f.comp ι
    have hl (x : S) : (q x).isLeft := by
      have he := congrArg Sum.isLeft (hf (ι x))
      simp only [Sum.isLeft_map] at he
      exact he
    let r : S → E := fun x => (q x).getLeft (hl x)
    have hr : Continuous r := by
      apply (Topology.IsEmbedding.inl : IsEmbedding (@Sum.inl E E')).continuous_iff.mpr
      have he : Sum.inl ∘ r = q := funext fun x => Sum.inl_getLeft (q x) (hl x)
      rw [he]
      exact q.continuous
    refine ⟨⟨r, hr⟩, ?_⟩
    intro x
    exact Sum.inl_injective
      ((congrArg (Sum.map π π') (Sum.inl_getLeft (q x) (hl x))).trans (hf (ι x)))
  · rintro ⟨f, hf⟩
    let e : S ≃ₜ (Sum.inl : M → M ⊕ M') '' S :=
      (Topology.IsEmbedding.inl : IsEmbedding (@Sum.inl M M')).homeomorphImage S
    refine ⟨⟨fun x => Sum.inl (f (e.symm x)),
      continuous_inl.comp (f.continuous.comp e.symm.continuous)⟩, ?_⟩
    intro x
    change Sum.inl (π (f (e.symm x))) = x.val
    rw [hf]
    exact congrArg Subtype.val (e.apply_symm_apply x)

/-- Sections over the right component of a sum are precisely sections
of the right map. The maps themselves need not be continuous. -/
theorem hasSection_sum_inr_iff (T : Set M') :
    HasSection (Sum.map π π') (Sum.inr '' T) ↔ HasSection π' T := by
  constructor
  · rintro ⟨f, hf⟩
    let ι : C(T, (Sum.inr : M' → M ⊕ M') '' T) :=
      ⟨fun x => ⟨Sum.inr x.val, ⟨x.val, x.property, rfl⟩⟩,
        (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
    let q : C(T, E ⊕ E') := f.comp ι
    have hr (x : T) : (q x).isRight := by
      have he := congrArg Sum.isRight (hf (ι x))
      simp only [Sum.isRight_map] at he
      exact he
    let r : T → E' := fun x => (q x).getRight (hr x)
    have hc : Continuous r := by
      apply (Topology.IsEmbedding.inr : IsEmbedding (@Sum.inr E E')).continuous_iff.mpr
      have he : Sum.inr ∘ r = q := funext fun x => Sum.inr_getRight (q x) (hr x)
      rw [he]
      exact q.continuous
    refine ⟨⟨r, hc⟩, ?_⟩
    intro x
    exact Sum.inr_injective
      ((congrArg (Sum.map π π') (Sum.inr_getRight (q x) (hr x))).trans (hf (ι x)))
  · rintro ⟨f, hf⟩
    let e : T ≃ₜ (Sum.inr : M' → M ⊕ M') '' T :=
      (Topology.IsEmbedding.inr : IsEmbedding (@Sum.inr M M')).homeomorphImage T
    refine ⟨⟨fun x => Sum.inr (f (e.symm x)),
      continuous_inr.comp (f.continuous.comp e.symm.continuous)⟩, ?_⟩
    intro x
    change Sum.inr (π' (f (e.symm x))) = x.val
    rw [hf]
    exact congrArg Subtype.val (e.apply_symm_apply x)

end Wormholes.SmoothOne
