module

public import Wormholes.SmoothArcComponent

/-!
# Reversal and concatenation of embedded interval arcs

The two parameters are joined by a translation, so no regularity of the
transition across the shared endpoint is needed. The extra neighborhood
condition at that endpoint makes the joined arc open away from its ends.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {M : Type*} [TopologicalSpace M]
variable (a : ChartArc M)

def reverseParam : Icc a.lo a.hi ≃ₜ Icc a.lo a.hi where
  toFun t := ⟨a.lo + a.hi - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun t := ⟨a.lo + a.hi - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv t := Subtype.ext (sub_sub_cancel _ _)
  right_inv t := Subtype.ext (sub_sub_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem reverseParam_middle :
    (a.path ∘ a.reverseParam) '' {z | a.lo < z.val ∧ z.val < a.hi} = a.middle := by
  rw [middle, image_comp]
  congr 1
  ext t
  constructor
  · rintro ⟨s, ⟨h₁, h₂⟩, rfl⟩
    change a.lo < a.lo + a.hi - s.val ∧ a.lo + a.hi - s.val < a.hi
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨a.reverseParam.symm t, ?_, a.reverseParam.apply_symm_apply t⟩
    change a.lo < a.lo + a.hi - t.val ∧ a.lo + a.hi - t.val < a.hi
    constructor <;> linarith

def reverse : ChartArc M where
  lo := a.lo
  hi := a.hi
  lt := a.lt
  path := ⟨a.path ∘ a.reverseParam, a.path.continuous.comp a.reverseParam.continuous⟩
  embedding := a.embedding.comp a.reverseParam.isEmbedding
  open_middle := a.reverseParam_middle.symm ▸ (show IsOpen a.middle from a.open_middle)

@[simp] theorem reverse_left : a.reverse.left = a.right := by
  apply congrArg a.path
  apply Subtype.ext
  change a.lo + a.hi - a.lo = a.hi
  ring

@[simp] theorem reverse_right : a.reverse.right = a.left := by
  apply congrArg a.path
  apply Subtype.ext
  change a.lo + a.hi - a.hi = a.lo
  ring

@[simp] theorem reverse_middle : a.reverse.middle = a.middle := a.reverseParam_middle

@[simp] theorem reverse_range : range a.reverse.path = range a.path :=
  a.reverseParam.surjective.range_comp _

variable (b : ChartArc M) (h : a.right = b.left)

include h in
theorem open_join_middle [T2Space M]
    (ho : a.right ∈ interior (range a.path ∪ range b.path)) :
    IsOpen (a.middle ∪ b.middle ∪ {a.right}) := by
  rw [isOpen_iff_mem_nhds]
  rintro x (hx | hx)
  · exact Filter.mem_of_superset ((a.open_middle.union b.open_middle).mem_nhds hx)
      subset_union_left
  · obtain rfl := mem_singleton_iff.mp hx
    have ha : a.right ∈ ({a.left} : Set M)ᶜ := a.left_ne_right.symm
    have hb : a.right ∈ ({b.right} : Set M)ᶜ := h ▸ b.left_ne_right
    filter_upwards [mem_interior_iff_mem_nhds.mp ho, isClosed_singleton.isOpen_compl.mem_nhds ha,
      isClosed_singleton.isOpen_compl.mem_nhds hb] with y hy hya hyb
    rw [a.range_eq, b.range_eq, ← h] at hy
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_compl_iff] at hy hya hyb ⊢
    tauto

/-- Join two intervals meeting at their common endpoint. -/
theorem exists_join [T2Space M] (h : a.right = b.left)
    (hi : range a.path ∩ range b.path = {a.right})
    (ho : a.right ∈ interior (range a.path ∪ range b.path)) :
    ∃ c : ChartArc M, c.left = a.left ∧ c.right = b.right ∧
      c.middle = a.middle ∪ b.middle ∪ {a.right} := by
  let d := a.hi - b.lo
  have hd : d + b.lo = a.hi := sub_add_cancel _ _
  have hl : a.hi < d + b.hi := by linarith [b.lt]
  have hr : a.lo < d + b.hi := a.lt.trans hl
  let D := Icc a.lo (d + b.hi)
  let L : Icc a.lo a.hi → D := fun t => ⟨t.val, t.property.1, t.property.2.trans hl.le⟩
  let R : Icc b.lo b.hi → D := fun t =>
    ⟨d + t.val, by constructor <;> linarith [a.lt, t.property.1, t.property.2]⟩
  have splitD (z : D) : (∃ t, L t = z) ∨ (∃ t, R t = z) := by
    rcases le_total z.val a.hi with hz | hz
    · exact Or.inl ⟨⟨z.val, z.property.1, hz⟩, rfl⟩
    · refine Or.inr ⟨⟨z.val - d, ?_⟩, Subtype.ext (add_sub_cancel _ _)⟩
      constructor <;> linarith [z.property.2]
  let p : C(D, M) :=
    ⟨fun z => if z.val ≤ a.hi then a.path (projIcc a.lo a.hi a.lt.le z.val)
      else b.path (projIcc b.lo b.hi b.lt.le (z.val - d)), by
      refine Continuous.if_le (a.path.continuous.comp (continuous_projIcc.comp
        continuous_subtype_val)) (b.path.continuous.comp (continuous_projIcc.comp
        (continuous_subtype_val.sub continuous_const))) continuous_subtype_val continuous_const ?_
      intro z hz
      rw [hz, show a.hi - d = b.lo by linarith,
        projIcc_of_right_le _ le_rfl, projIcc_of_le_left _ le_rfl]
      exact h⟩
  have pL (t : Icc a.lo a.hi) : p (L t) = a.path t := by
    change (if t.val ≤ a.hi then a.path (projIcc _ _ _ t.val) else _) = _
    rw [ite_eq_left t.property.2, projIcc_of_mem _ t.property]
  have pR (t : Icc b.lo b.hi) : p (R t) = b.path t := by
    change (if d + t.val ≤ a.hi then a.path (projIcc _ _ _ (d + t.val))
      else b.path (projIcc _ _ _ (d + t.val - d))) = _
    split_ifs with ht
    · have he : t.val = b.lo := by linarith [t.property.1]
      rw [he, hd, projIcc_of_right_le _ le_rfl]
      exact h.trans (congrArg b.path (Subtype.ext he.symm))
    · rw [add_sub_cancel_left, projIcc_of_mem _ t.property]
  have cross (s : Icc a.lo a.hi) (t : Icc b.lo b.hi) (e : a.path s = b.path t) :
      L s = R t := by
    have he : a.path s ∈ range a.path ∩ range b.path := ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩
    rw [hi, mem_singleton_iff] at he
    have hs : s.val = a.hi := congrArg Subtype.val (a.embedding.injective he)
    have ht : t.val = b.lo :=
      congrArg Subtype.val (b.embedding.injective (e.symm.trans (he.trans h)))
    apply Subtype.ext
    change s.val = d + t.val
    rw [hs, ht, hd]
  have inj : Function.Injective p := by
    intro u v huv
    rcases splitD u with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases splitD v with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp only [pL, pR] at huv
    · exact congrArg L (a.embedding.injective huv)
    · exact cross _ _ huv
    · exact (cross _ _ huv.symm).symm
    · exact congrArg R (b.embedding.injective huv)
  have mid : p '' {z | a.lo < z.val ∧ z.val < d + b.hi} =
      a.middle ∪ b.middle ∪ {a.right} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      rcases splitD z with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [pL]
        rcases t.property.2.eq_or_lt with ht | ht
        · exact Or.inr (congrArg a.path (Subtype.ext ht))
        · exact Or.inl (Or.inl ((a.path_mem_middle t).mpr ⟨hz, ht⟩))
      · rw [pR]
        rcases t.property.1.eq_or_lt with ht | ht
        · exact Or.inr ((congrArg b.path (Subtype.ext ht.symm)).trans h.symm)
        · exact Or.inl (Or.inr ((b.path_mem_middle t).mpr
            ⟨ht, lt_of_add_lt_add_left hz'⟩))
    · rintro ((⟨s, ⟨hs, hs'⟩, rfl⟩ | ⟨t, ⟨ht, ht'⟩, rfl⟩) | hx)
      · exact ⟨L s, ⟨hs, hs'.trans hl⟩, pL s⟩
      · refine ⟨R t, ⟨?_, add_lt_add_right ht' d⟩, pR t⟩
        change a.lo < d + t.val
        linarith [a.lt]
      · exact ⟨L ⟨a.hi, a.lt.le, le_rfl⟩, ⟨a.lt, hl⟩,
          (pL _).trans (mem_singleton_iff.mp hx).symm⟩
  let c : ChartArc M :=
    ⟨a.lo, d + b.hi, hr, p, (p.continuous.isClosedEmbedding inj).isEmbedding,
      mid.symm ▸ a.open_join_middle b h ho⟩
  exact ⟨c, pL ⟨a.lo, le_rfl, a.lt.le⟩, pR ⟨b.hi, b.lt.le, le_rfl⟩, mid⟩

end Wormholes.SmoothOne.ChartArc
