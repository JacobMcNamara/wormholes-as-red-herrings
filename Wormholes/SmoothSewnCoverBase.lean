module

public import Wormholes.SmoothGlueBase

/-!
# Identifying the two marked fibers of a principal covering

The only identifications in the total space are the pairs obtained by
acting on both chosen lifts by a common quaternion. This description
also gives a descent operation for functions agreeing on the paired lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology PinPoint.Stable

variable {M N E : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    {B : Set M} {C : Set N} {a b : B}
    (gluing : Glue B C a b) (hp : IsQuotientCoveringMap π FrameLifts)
    (s : π ⁻¹' {a.val}) (t : π ⁻¹' {b.val})

include gluing hp in
theorem sew_distinct (q r : FrameLifts) : q • s.val ≠ r • t.val := by
  intro he
  have h := congrArg π he
  rw [hp.map_smul, hp.map_smul] at h
  exact gluing.ne (Subtype.ext (s.property.symm.trans (h.trans t.property)))

def sewSetoid : Setoid E where
  r x y := x = y ∨ (∃ q : FrameLifts, x = q • s.val ∧ y = q • t.val) ∨
    (∃ q : FrameLifts, x = q • t.val ∧ y = q • s.val)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨q, hx, hy⟩ | ⟨q, hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨q, hy, hx⟩)
      · exact Or.inr (Or.inl ⟨q, hy, hx⟩)
    · rintro x y z h₁ h₂
      rcases h₁ with rfl | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨r, h, _⟩ | ⟨r, h, rfl⟩
        · exact Or.inr (Or.inl ⟨q, rfl, rfl⟩)
        · exact (gluing.sew_distinct hp s t r q h.symm).elim
        · obtain rfl := hp.isCancelSMul.right_cancel q r t.val h
          exact Or.inl rfl
      · rcases h₂ with rfl | ⟨r, h, rfl⟩ | ⟨r, h, _⟩
        · exact Or.inr (Or.inr ⟨q, rfl, rfl⟩)
        · obtain rfl := hp.isCancelSMul.right_cancel q r s.val h
          exact Or.inl rfl
        · exact (gluing.sew_distinct hp s t q r h).elim

/-- The graph consists of the diagonal and two finite families of pairs. -/
theorem sewSetoid_closed [T2Space E] :
    IsClosed {p : E × E | gluing.sewSetoid hp s t p.1 p.2} := by
  have h : {p : E × E | gluing.sewSetoid hp s t p.1 p.2} = Set.diagonal E ∪
      (range (fun q : FrameLifts => (q • s.val, q • t.val)) ∪
        range (fun q : FrameLifts => (q • t.val, q • s.val))) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, mem_diagonal_iff, mem_range, Prod.mk.injEq]
    change (x = y ∨ (∃ q : FrameLifts, x = q • s.val ∧ y = q • t.val) ∨
      (∃ q : FrameLifts, x = q • t.val ∧ y = q • s.val)) ↔ _
    exact or_congr Iff.rfl (or_congr (exists_congr fun _ => and_congr eq_comm eq_comm)
      (exists_congr fun _ => and_congr eq_comm eq_comm))
  rw [h]
  exact isClosed_diagonal.union ((finite_range _).isClosed.union (finite_range _).isClosed)

def Sewn := Quotient (gluing.sewSetoid hp s t)

instance sewnTopology : TopologicalSpace (gluing.Sewn hp s t) :=
  inferInstanceAs (TopologicalSpace (Quotient (gluing.sewSetoid hp s t)))

def sewMap : E → gluing.Sewn hp s t := Quotient.mk (gluing.sewSetoid hp s t)

theorem sewMap_quotient : IsQuotientMap (gluing.sewMap hp s t) :=
  isQuotientMap_quotient_mk' (s := gluing.sewSetoid hp s t)

theorem sewMap_surjective : Function.Surjective (gluing.sewMap hp s t) :=
  (gluing.sewMap_quotient hp s t).surjective

theorem sewMap_continuous : Continuous (gluing.sewMap hp s t) :=
  (gluing.sewMap_quotient hp s t).continuous

instance sewnCompact [CompactSpace E] : CompactSpace (gluing.Sewn hp s t) :=
  (gluing.sewMap_surjective hp s t).compactSpace (gluing.sewMap_continuous hp s t)

theorem sewMap_eq (x y : E) :
    gluing.sewMap hp s t x = gluing.sewMap hp s t y ↔
      x = y ∨ (∃ q : FrameLifts, x = q • s.val ∧ y = q • t.val) ∨
        (∃ q : FrameLifts, x = q • t.val ∧ y = q • s.val) :=
  Quotient.eq (r := gluing.sewSetoid hp s t)

theorem sewMap_smul_seam (q : FrameLifts) :
    gluing.sewMap hp s t (q • s.val) = gluing.sewMap hp s t (q • t.val) :=
  (gluing.sewMap_eq hp s t _ _).mpr (Or.inr (Or.inl ⟨q, rfl, rfl⟩))

theorem sewMap_seam : gluing.sewMap hp s t s.val = gluing.sewMap hp s t t.val := by
  simpa using gluing.sewMap_smul_seam hp s t 1

/-- Every original fiber embeds into the quotient. -/
theorem sewMap_fiber_injective {x y : E} (hxy : π x = π y)
    (h : gluing.sewMap hp s t x = gluing.sewMap hp s t y) : x = y := by
  rcases (gluing.sewMap_eq hp s t _ _).mp h with e | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact e
  · rw [hp.map_smul, hp.map_smul] at hxy
    exact (gluing.ne (Subtype.ext (s.property.symm.trans (hxy.trans t.property)))).elim
  · rw [hp.map_smul, hp.map_smul] at hxy
    exact (gluing.ne (Subtype.ext (s.property.symm.trans (hxy.symm.trans t.property)))).elim

def sewLift {Z : Type*} (f : E → Z) (h : ∀ q : FrameLifts, f (q • s.val) = f (q • t.val)) :
    gluing.Sewn hp s t → Z :=
  Quotient.lift (s := gluing.sewSetoid hp s t) f (by
    rintro x y (rfl | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩)
    · rfl
    · exact h q
    · exact (h q).symm)

@[simp] theorem sewLift_map {Z : Type*} (f : E → Z)
    (h : ∀ q : FrameLifts, f (q • s.val) = f (q • t.val)) (x : E) :
    gluing.sewLift hp s t f h (gluing.sewMap hp s t x) = f x := rfl

theorem sewLift_continuous {Z : Type*} [TopologicalSpace Z] (f : E → Z)
    (h : ∀ q : FrameLifts, f (q • s.val) = f (q • t.val)) (hf : Continuous f) :
    Continuous (gluing.sewLift hp s t f h) :=
  (gluing.sewMap_quotient hp s t).continuous_iff.mpr hf

end Wormholes.SmoothOne.Glue
