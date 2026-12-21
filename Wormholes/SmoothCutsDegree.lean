module

public import Wormholes.SmoothCuts
public import Wormholes.SmoothArcComponent

/-! # The number of subdivision pieces incident to a cut point -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology
open scoped Classical

variable {M : Type*} [TopologicalSpace M]

private theorem cutPair_left_unique (a : ChartArc M) (F : Finset M)
    (p q : a.cutPairs F) (he : p.val.1 = q.val.1) : p = q := by
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
  have hqm := Finset.mem_product.mp (Finset.mem_filter.mp q.property).1
  have hpq : p.val.2 ≤ q.val.2 := by
    rcases hp.2 q.val.2 hqm.2 with h | h
    · exact (not_lt_of_ge h (he ▸ hq.1)).elim
    · exact h
  have hqp : q.val.2 ≤ p.val.2 := by
    rcases hq.2 p.val.2 hpm.2 with h | h
    · exact (not_lt_of_ge h (he ▸ hp.1)).elim
    · exact h
  exact Subtype.ext (Prod.ext he (le_antisymm hpq hqp))

private theorem cutPair_right_unique (a : ChartArc M) (F : Finset M)
    (p q : a.cutPairs F) (he : p.val.2 = q.val.2) : p = q := by
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
  have hqm := Finset.mem_product.mp (Finset.mem_filter.mp q.property).1
  have hpq : p.val.1 ≤ q.val.1 := by
    rcases hq.2 p.val.1 hpm.1 with h | h
    · exact h
    · exact (not_lt_of_ge h (he ▸ hp.1)).elim
  have hqp : q.val.1 ≤ p.val.1 := by
    rcases hp.2 q.val.1 hqm.1 with h | h
    · exact h
    · exact (not_lt_of_ge h (he ▸ hq.1)).elim
  exact Subtype.ext (Prod.ext (le_antisymm hpq hqp) he)

theorem subdivision_left_unique (a : ChartArc M) (F : Finset M)
    {b c : ChartArc M} (hb : b ∈ a.subdivision F) (hc : c ∈ a.subdivision F)
    (he : b.left = c.left) : b = c := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  exact congrArg (a.cutArc F) (cutPair_left_unique a F p q (a.embedding.injective he))

theorem subdivision_right_unique (a : ChartArc M) (F : Finset M)
    {b c : ChartArc M} (hb : b ∈ a.subdivision F) (hc : c ∈ a.subdivision F)
    (he : b.right = c.right) : b = c := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  exact congrArg (a.cutArc F) (cutPair_right_unique a F p q (a.embedding.injective he))

theorem subdivision_opposite_disjoint (a : ChartArc M) (F : Finset M)
    {b c : ChartArc M} (hb : b ∈ a.subdivision F) (hc : c ∈ a.subdivision F)
    (he : b.right = c.left) : Disjoint b.middle c.middle := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hc
  have hpq : p.val.2 = q.val.1 := a.embedding.injective he
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [cutArc,restrict_middle] at hx hy
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,he⟩ := hy
  have hwz := a.embedding.injective he
  subst w
  exact (not_lt_of_ge hz.2.le) (hpq ▸ hw.1)

theorem subdivision_start_lt (a : ChartArc M) (F : Finset M)
    {b : ChartArc M} (hb : b ∈ a.subdivision F) (z : Icc a.lo a.hi)
    (he : a.path z = b.left) : z.val < a.hi := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  have hz : z = p.val.1 := a.embedding.injective he
  rw [hz]
  have hp : p.val.1.val < p.val.2.val := (Finset.mem_filter.mp p.property).2.1
  exact hp.trans_le p.val.2.property.2

theorem subdivision_end_lt (a : ChartArc M) (F : Finset M)
    {b : ChartArc M} (hb : b ∈ a.subdivision F) (z : Icc a.lo a.hi)
    (he : a.path z = b.right) : a.lo < z.val := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  have hz : z = p.val.2 := a.embedding.injective he
  rw [hz]
  exact p.val.1.property.1.trans_lt (Finset.mem_filter.mp p.property).2.1

theorem exists_subdivision_start (a : ChartArc M) (F : Finset M)
    (hr : a.right ∈ F) (z : Icc a.lo a.hi) (hz : a.path z ∈ F)
    (hlt : z.val < a.hi) : ∃ b ∈ a.subdivision F, b.left = a.path z := by
  obtain ⟨r,hrF,hzr,hmin⟩ := Finset.exists_next_right
    (show ∃ r ∈ a.cutParams F, z < r from
      ⟨⟨a.hi,a.lt.le,le_rfl⟩,(a.mem_cutParams F _).mpr hr,hlt⟩)
  have hp : (z,r) ∈ a.cutPairs F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(a.mem_cutParams F z).mpr hz,hrF⟩,hzr,?_⟩
    intro w hw
    by_cases hzw : z < w
    · exact Or.inr (hmin w hw hzw)
    · exact Or.inl (le_of_not_gt hzw)
  exact ⟨a.cutArc F ⟨(z,r),hp⟩,
    Finset.mem_image.mpr ⟨⟨(z,r),hp⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

theorem exists_subdivision_end (a : ChartArc M) (F : Finset M)
    (hl : a.left ∈ F) (z : Icc a.lo a.hi) (hz : a.path z ∈ F)
    (hlt : a.lo < z.val) : ∃ b ∈ a.subdivision F, b.right = a.path z := by
  obtain ⟨l,hlF,hlz,hmax⟩ := Finset.exists_next_left
    (show ∃ l ∈ a.cutParams F, l < z from
      ⟨⟨a.lo,le_rfl,a.lt.le⟩,(a.mem_cutParams F _).mpr hl,hlt⟩)
  have hp : (l,z) ∈ a.cutPairs F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hlF,(a.mem_cutParams F z).mpr hz⟩,hlz,?_⟩
    intro w hw
    by_cases hwz : w < z
    · exact Or.inl (hmax w hw hwz)
    · exact Or.inr (le_of_not_gt hwz)
  exact ⟨a.cutArc F ⟨(l,z),hp⟩,
    Finset.mem_image.mpr ⟨⟨(l,z),hp⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

def incidentMiddles (a : ChartArc M) (F : Finset M) (v : M) : Finset (Set M) :=
  ((a.subdivision F).filter fun b => v = b.left ∨ v = b.right).image ChartArc.middle

@[simp] theorem mem_incidentMiddles (a : ChartArc M) (F : Finset M) (v : M) (U : Set M) :
    U ∈ a.incidentMiddles F v ↔
      ∃ b ∈ a.subdivision F, (v = b.left ∨ v = b.right) ∧ b.middle = U := by
  simp [incidentMiddles, and_assoc]

private theorem incidentMiddles_pair (a : ChartArc M) (F : Finset M) (v : M)
    {b c : ChartArc M} (hb : b ∈ a.subdivision F) (hc : c ∈ a.subdivision F)
    (he : b.right = v) (hs : c.left = v) :
    a.incidentMiddles F v = {b.middle,c.middle} := by
  ext U
  rw [mem_incidentMiddles]
  constructor
  · rintro ⟨d,hd,hdv,rfl⟩
    rcases hdv with hdv | hdv
    · have hdEq := a.subdivision_left_unique F hd hc (hdv.symm.trans hs.symm)
      subst d
      simp
    · have hdEq := a.subdivision_right_unique F hd hb (hdv.symm.trans he.symm)
      subst d
      simp
  · intro hU
    rcases Finset.mem_insert.mp hU with hU | hU
    · subst U
      exact ⟨b,hb,Or.inr he.symm,rfl⟩
    · have hU := Finset.mem_singleton.mp hU
      subst U
      exact ⟨c,hc,Or.inl hs.symm,rfl⟩

private theorem incidentMiddles_start (a : ChartArc M) (F : Finset M) (v : M)
    {b : ChartArc M} (hb : b ∈ a.subdivision F) (hs : b.left = v)
    (hn : ∀ c ∈ a.subdivision F, v ≠ c.right) :
    a.incidentMiddles F v = {b.middle} := by
  ext U
  rw [mem_incidentMiddles, Finset.mem_singleton]
  constructor
  · rintro ⟨c,hc,hcv,rfl⟩
    rcases hcv with he | he
    · exact congrArg ChartArc.middle
        (a.subdivision_left_unique F hc hb (he.symm.trans hs.symm))
    · exact (hn c hc he).elim
  · rintro rfl
    exact ⟨b,hb,Or.inl hs.symm,rfl⟩

private theorem incidentMiddles_end (a : ChartArc M) (F : Finset M) (v : M)
    {b : ChartArc M} (hb : b ∈ a.subdivision F) (hs : b.right = v)
    (hn : ∀ c ∈ a.subdivision F, v ≠ c.left) :
    a.incidentMiddles F v = {b.middle} := by
  ext U
  rw [mem_incidentMiddles, Finset.mem_singleton]
  constructor
  · rintro ⟨c,hc,hcv,rfl⟩
    rcases hcv with he | he
    · exact (hn c hc he).elim
    · exact congrArg ChartArc.middle
        (a.subdivision_right_unique F hc hb (he.symm.trans hs.symm))
  · rintro rfl
    exact ⟨b,hb,Or.inr hs.symm,rfl⟩

/-- An interior cut has one interval on each side; an endpoint cut has only one. -/
theorem subdivision_degree (a : ChartArc M) (F : Finset M)
    (hl : a.left ∈ F) (hr : a.right ∈ F) {v : M}
    (hv : v ∈ F) (hvr : v ∈ Set.range a.path) :
    (((a.subdivision F).filter fun b => v = b.left ∨ v = b.right).image ChartArc.middle).card =
      if v ∈ a.middle then 2 else 1 := by
  change (a.incidentMiddles F v).card = _
  obtain ⟨z,rfl⟩ := hvr
  by_cases hm : a.path z ∈ a.middle
  · obtain ⟨hlo,hhi⟩ := (a.path_mem_middle z).mp hm
    obtain ⟨b,hb,he⟩ := a.exists_subdivision_end F hl z hv hlo
    obtain ⟨c,hc,hs⟩ := a.exists_subdivision_start F hr z hv hhi
    have hd := a.subdivision_opposite_disjoint F hb hc (he.trans hs.symm)
    have hn : b.middle ≠ c.middle := by
      intro h
      obtain ⟨x,hx⟩ := b.middle_nonempty
      exact Set.disjoint_left.mp hd hx (h ▸ hx)
    rw [ite_eq_left hm, incidentMiddles_pair a F _ hb hc he hs]
    exact Finset.card_pair hn
  · rw [ite_eq_right hm]
    by_cases hlo : a.lo < z.val
    · obtain ⟨b,hb,he⟩ := a.exists_subdivision_end F hl z hv hlo
      have hn : ∀ c ∈ a.subdivision F, a.path z ≠ c.left := by
        intro c hc he
        exact hm ((a.path_mem_middle z).mpr ⟨hlo,a.subdivision_start_lt F hc z he⟩)
      rw [incidentMiddles_end a F _ hb he hn]
      exact Finset.card_singleton _
    · have hhi : z.val < a.hi := by
        calc
          z.val = a.lo := le_antisymm (not_lt.mp hlo) z.property.1
          _ < a.hi := a.lt
      obtain ⟨b,hb,hs⟩ := a.exists_subdivision_start F hr z hv hhi
      have hn : ∀ c ∈ a.subdivision F, a.path z ≠ c.right := by
        intro c hc he
        exact hlo (a.subdivision_end_lt F hc z he)
      rw [incidentMiddles_start a F _ hb hs hn]
      exact Finset.card_singleton _

end Wormholes.SmoothOne.ChartArc
