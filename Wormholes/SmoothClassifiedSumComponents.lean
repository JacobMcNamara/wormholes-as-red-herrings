module

public import Wormholes.SmoothClassifiedSumBase

/-! # Closed connected components of a disjoint union -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def componentInl (c : ConnectedComponents M) : ConnectedComponents (M ⊕ N) :=
  ConnectedComponents.mk (.inl (part_nonempty c).choose)

def componentInr (c : ConnectedComponents N) : ConnectedComponents (M ⊕ N) :=
  ConnectedComponents.mk (.inr (part_nonempty c).choose)

theorem componentInl_part (c : ConnectedComponents M) :
    part (componentInl (N := N) c) = Sum.inl '' part c := by
  rw [componentInl, part_mk, connectedComponent_inl]
  have hx : ConnectedComponents.mk (part_nonempty c).choose = c := (part_nonempty c).choose_spec
  exact congrArg (fun s : Set M => (Sum.inl : M → M ⊕ N) '' s)
    ((part_mk _).symm.trans (congrArg part hx))

theorem componentInr_part (c : ConnectedComponents N) :
    part (componentInr (M := M) c) = Sum.inr '' part c := by
  rw [componentInr, part_mk, connectedComponent_inr]
  have hx : ConnectedComponents.mk (part_nonempty c).choose = c := (part_nonempty c).choose_spec
  exact congrArg (fun s : Set N => (Sum.inr : N → M ⊕ N) '' s)
    ((part_mk _).symm.trans (congrArg part hx))

namespace ClosedPart

variable {B : Set M} {C : Set N}

def sumInl (C : Set N) (c : ClosedPart B) : ClosedPart (B.disjSum C) :=
  ⟨componentInl c.val, by
    rw [componentInl_part]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hb
    exact Set.disjoint_left.mp c.property hx (by simpa using hb)⟩

def sumInr (B : Set M) (c : ClosedPart C) : ClosedPart (B.disjSum C) :=
  ⟨componentInr c.val, by
    rw [componentInr_part]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hb
    exact Set.disjoint_left.mp c.property hx (by simpa using hb)⟩

@[simp] theorem sumInl_points (C : Set N) (c : ClosedPart B) :
    (sumInl C c).points = Sum.inl '' c.points := componentInl_part c.val

@[simp] theorem sumInr_points (B : Set M) (c : ClosedPart C) :
    (sumInr B c).points = Sum.inr '' c.points := componentInr_part c.val

theorem sumInl_injective (C : Set N) : Function.Injective (sumInl (B := B) C) := by
  intro c d he
  have hp := congrArg points he
  rw [sumInl_points, sumInl_points] at hp
  exact Subtype.ext (part_injective (Sum.inl_injective.image_injective hp))

theorem sumInr_injective (B : Set M) : Function.Injective (sumInr (C := C) B) := by
  intro c d he
  have hp := congrArg points he
  rw [sumInr_points, sumInr_points] at hp
  exact Subtype.ext (part_injective (Sum.inr_injective.image_injective hp))

theorem sumInl_ne_sumInr (c : ClosedPart B) (d : ClosedPart C) :
    sumInl C c ≠ sumInr B d := by
  intro he
  have hp := congrArg points he
  rw [sumInl_points, sumInr_points] at hp
  obtain ⟨x, hx⟩ := part_nonempty c.val
  have hm : Sum.inl x ∈ Sum.inr '' d.points := hp ▸ ⟨x, hx, rfl⟩
  simp at hm

end ClosedPart

/-- Closed components of a disjoint union retain the summand they come from. -/
def closedPartSumEquiv (B : Set M) (C : Set N) :
    ClosedPart B ⊕ ClosedPart C ≃ ClosedPart (B.disjSum C) :=
  Equiv.ofBijective (Sum.elim (ClosedPart.sumInl C) (ClosedPart.sumInr B)) (by
    constructor
    · intro c d he
      cases c with
      | inl c =>
        cases d with
        | inl d => exact congrArg Sum.inl (ClosedPart.sumInl_injective C he)
        | inr d => exact (ClosedPart.sumInl_ne_sumInr c d he).elim
      | inr c =>
        cases d with
        | inl d => exact (ClosedPart.sumInl_ne_sumInr d c he.symm).elim
        | inr d => exact congrArg Sum.inr (ClosedPart.sumInr_injective B he)
    · intro d
      obtain ⟨z, hz⟩ := part_nonempty d.val
      have hd : part d.val = connectedComponent z := by
        rw [← (show ConnectedComponents.mk z = d.val from hz), part_mk]
      cases z with
      | inl x =>
        have hc : Disjoint (part (ConnectedComponents.mk x)) B := by
          apply Set.disjoint_left.mpr
          intro y hy hb
          apply Set.disjoint_left.mp d.property
          · rw [hd, connectedComponent_inl]
            exact ⟨y, by simpa only [part_mk] using hy, rfl⟩
          · simpa using hb
        let c : ClosedPart B := ⟨ConnectedComponents.mk x, hc⟩
        refine ⟨Sum.inl c, ?_⟩
        apply Subtype.ext
        apply part_injective
        change part (componentInl c.val) = part d.val
        rw [componentInl_part, hd, connectedComponent_inl]
        simp [c]
      | inr x =>
        have hc : Disjoint (part (ConnectedComponents.mk x)) C := by
          apply Set.disjoint_left.mpr
          intro y hy hb
          apply Set.disjoint_left.mp d.property
          · rw [hd, connectedComponent_inr]
            exact ⟨y, by simpa only [part_mk] using hy, rfl⟩
          · simpa using hb
        let c : ClosedPart C := ⟨ConnectedComponents.mk x, hc⟩
        refine ⟨Sum.inr c, ?_⟩
        apply Subtype.ext
        apply part_injective
        change part (componentInr c.val) = part d.val
        rw [componentInr_part, hd, connectedComponent_inr]
        simp [c])

@[simp] theorem closedPartSumEquiv_inl (B : Set M) (C : Set N) (c : ClosedPart B) :
    (closedPartSumEquiv B C (.inl c)).points = Sum.inl '' c.points :=
  ClosedPart.sumInl_points C c

@[simp] theorem closedPartSumEquiv_inr (B : Set M) (C : Set N) (c : ClosedPart C) :
    (closedPartSumEquiv B C (.inr c)).points = Sum.inr '' c.points :=
  ClosedPart.sumInr_points B c

end Wormholes.SmoothOne
