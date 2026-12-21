module

public import Wormholes.SmoothGlueBase

/-! # A parametrized interval becomes a loop after identifying its ends -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {M : Type*} [TopologicalSpace M]

namespace ChartArc

/-- The canonical traversal is the arc chart composed with the standard
affine homeomorphism from the unit interval. -/
theorem traverse_parameter (a : ChartArc M) (t : unitInterval) :
    a.traverse t = a.path ((iccHomeoI a.lo a.hi a.lt).symm t) := by
  change a.path (Icc.convexComb _ _ t) = _
  congr 1
  apply Subtype.ext
  simp only [Icc.coe_convexComb, iccHomeoI_symm_apply_coe]
  ring

theorem traverse_injective (a : ChartArc M) : Function.Injective a.traverse := by
  intro s t h
  apply (iccHomeoI a.lo a.hi a.lt).symm.injective
  apply a.embedding.injective
  simpa only [a.traverse_parameter] using h

theorem traverse_range_eq (a : ChartArc M) : Set.range a.traverse = Set.range a.path := by
  apply Set.Subset.antisymm a.traverse_range
  rintro _ ⟨x, rfl⟩
  refine ⟨iccHomeoI a.lo a.hi a.lt x, ?_⟩
  rw [a.traverse_parameter, Homeomorph.symm_apply_apply]

end ChartArc

namespace Classified

variable {B : Set M} (h : Classified B)

theorem travel_injective (x : B) : Function.Injective (h.travel x) :=
  (h.arc x).traverse_injective

theorem travel_range_eq (x : B) : Set.range (h.travel x) = connectedComponent x.val :=
  ((h.arc x).traverse_range_eq).trans (h.arc_range x)

end Classified

namespace Glue

variable {N : Type*} [TopologicalSpace N] {B : Set M} {C : Set N}
  {a b : B} (gluing : Glue B C a b)

/-- The loop formed by traversing the interval from `b` to its mate `a`
and identifying those endpoints. -/
def loop (h : Classified B) (hm : h.mate b = a) : Path (gluing.quotientMap b.val) (gluing.quotientMap b.val) :=
  ((h.travel b).map gluing.cont).cast rfl
    ((congrArg (fun x : B => gluing.quotientMap x.val) hm).trans gluing.seam).symm

@[simp] theorem loop_apply (h : Classified B) (hm : h.mate b = a) (t : unitInterval) :
    gluing.loop h hm t = gluing.quotientMap (h.travel b t) := rfl

theorem loop_range (h : Classified B) (hm : h.mate b = a) :
    Set.range (gluing.loop h hm) = gluing.quotientMap '' connectedComponent b.val := by
  change Set.range (gluing.quotientMap ∘ h.travel b) = _
  rw [Set.range_comp, h.travel_range_eq]

/-- The glued parametrization identifies just the two endpoint parameters. -/
theorem loop_fiber (h : Classified B) (hm : h.mate b = a) (s t : unitInterval) :
    gluing.loop h hm s = gluing.loop h hm t ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hend : h.travel b 1 = a.val := (h.travel b).target.trans (congrArg Subtype.val hm)
  have hzero (z : unitInterval) : h.travel b z = b.val ↔ z = 0 := by
    constructor
    · intro he
      exact h.travel_injective b (he.trans (h.travel b).source.symm)
    · rintro rfl
      exact (h.travel b).source
  have hone (z : unitInterval) : h.travel b z = a.val ↔ z = 1 := by
    constructor
    · intro he
      exact h.travel_injective b (he.trans hend.symm)
    · rintro rfl
      exact hend
  rw [gluing.loop_apply, gluing.loop_apply, gluing.fiber,
    (h.travel_injective b).eq_iff, hzero, hzero, hone, hone]
  tauto

end Glue

end Wormholes.SmoothOne
