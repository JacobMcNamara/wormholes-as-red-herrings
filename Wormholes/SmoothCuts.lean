module

public import Wormholes.SmoothCutsOrder
public import Wormholes.SmoothCutsArc

/-! # Finite subdivision of a compact embedded arc -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology
open scoped Classical

variable {M : Type*} [TopologicalSpace M]

def cutParams (a : ChartArc M) (F : Finset M) : Finset (Icc a.lo a.hi) :=
  F.preimage a.path a.embedding.injective.injOn

@[simp] theorem mem_cutParams (a : ChartArc M) (F : Finset M) (z : Icc a.lo a.hi) :
    z ∈ a.cutParams F ↔ a.path z ∈ F := Finset.mem_preimage

/-- Consecutive ordered pairs of cut parameters. -/
def cutPairs (a : ChartArc M) (F : Finset M) :
    Finset (Icc a.lo a.hi × Icc a.lo a.hi) :=
  ((a.cutParams F).product (a.cutParams F)).filter
    (fun p => p.1 < p.2 ∧ ∀ z ∈ a.cutParams F, z ≤ p.1 ∨ p.2 ≤ z)

def cutArc (a : ChartArc M) (F : Finset M) (p : a.cutPairs F) : ChartArc M :=
  a.restrict p.val.1.val p.val.2.val p.val.1.property.1
    (Finset.mem_filter.mp p.property).2.1 p.val.2.property.2

theorem cutArc_spec (a : ChartArc M) (F : Finset M) (p : a.cutPairs F) :
    (a.cutArc F p).left ∈ F ∧ (a.cutArc F p).right ∈ F ∧
      Disjoint (a.cutArc F p).middle (F : Set M) ∧
      (a.cutArc F p).middle ⊆ Set.range a.path := by
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
  have hgap := (Finset.mem_filter.mp p.property).2.2
  refine ⟨?_,?_,?_,?_⟩
  · change a.path p.val.1 ∈ F
    exact (a.mem_cutParams F _).mp hmem.1
  · change a.path p.val.2 ∈ F
    exact (a.mem_cutParams F _).mp hmem.2
  · apply Set.disjoint_left.mpr
    intro x hx hF
    rw [cutArc, restrict_middle] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rcases hgap z ((a.mem_cutParams F z).mpr hF) with he | he
    · exact (not_lt_of_ge he) hz.1
    · exact (not_lt_of_ge he) hz.2
  · intro x hx
    rw [cutArc, restrict_middle] at hx
    obtain ⟨z,_,rfl⟩ := hx
    exact ⟨z,rfl⟩

theorem exists_cutArc (a : ChartArc M) (F : Finset M)
    (hl : a.left ∈ F) (hr : a.right ∈ F) {x : M}
    (hx : x ∈ Set.range a.path) (hF : x ∉ F) :
    ∃ p : a.cutPairs F, x ∈ (a.cutArc F p).middle := by
  obtain ⟨z,rfl⟩ := hx
  have hzlo : a.lo < z.val := by
    apply lt_of_le_of_ne z.property.1
    intro he
    have hz : z = ⟨a.lo,le_rfl,a.lt.le⟩ := Subtype.ext he.symm
    exact hF (hz ▸ hl)
  have hzhi : z.val < a.hi := by
    apply lt_of_le_of_ne z.property.2
    intro he
    have hz : z = ⟨a.hi,a.lt.le,le_rfl⟩ := Subtype.ext he
    exact hF (hz ▸ hr)
  have hzF : z ∉ a.cutParams F := by simpa using hF
  obtain ⟨l,hlF,r,hrF,hlz,hzr,hgap⟩ := finset_bracket (a.cutParams F) z hzF
    ⟨⟨a.lo,le_rfl,a.lt.le⟩,(a.mem_cutParams F _).mpr hl,hzlo⟩
    ⟨⟨a.hi,a.lt.le,le_rfl⟩,(a.mem_cutParams F _).mpr hr,hzhi⟩
  have hp : (l,r) ∈ a.cutPairs F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlF,hrF⟩,hlz.trans hzr,hgap⟩
  refine ⟨⟨(l,r),hp⟩,?_⟩
  rw [cutArc, restrict_middle]
  exact ⟨z,⟨hlz,hzr⟩,rfl⟩

/-- Every non-cut point lies in a subarc with cut endpoints and cut-free open middle. -/
theorem exists_subarc (a : ChartArc M) (F : Finset M)
    (hl : a.left ∈ F) (hr : a.right ∈ F) {x : M}
    (hx : x ∈ Set.range a.path) (hF : x ∉ F) :
    ∃ b : ChartArc M, b.left ∈ F ∧ b.right ∈ F ∧ x ∈ b.middle ∧
      Disjoint b.middle (F : Set M) ∧ b.middle ⊆ Set.range a.path := by
  obtain ⟨p,hp⟩ := a.exists_cutArc F hl hr hx hF
  have hs := a.cutArc_spec F p
  exact ⟨a.cutArc F p,hs.1,hs.2.1,hp,hs.2.2⟩

/-- All consecutive cut intervals, with their original parametrizations retained. -/
def subdivision (a : ChartArc M) (F : Finset M) : Finset (ChartArc M) :=
  (a.cutPairs F).attach.image (a.cutArc F)

theorem subdivision_spec (a : ChartArc M) (F : Finset M) {b : ChartArc M}
    (hb : b ∈ a.subdivision F) :
    b.left ∈ F ∧ b.right ∈ F ∧ Disjoint b.middle (F : Set M) ∧
      b.middle ⊆ Set.range a.path := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
  exact a.cutArc_spec F p

/-- Finitely many open subarcs cover exactly the original arc with its cuts removed. -/
theorem subdivision_cover (a : ChartArc M) (F : Finset M)
    (hl : a.left ∈ F) (hr : a.right ∈ F) :
    (⋃ b ∈ a.subdivision F, b.middle) = Set.range a.path \ (F : Set M) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro ⟨b,hb,hx⟩
    have hs := a.subdivision_spec F hb
    exact ⟨hs.2.2.2 hx,fun hF => Set.disjoint_left.mp hs.2.2.1 hx hF⟩
  · rintro ⟨hx,hF⟩
    obtain ⟨p,hp⟩ := a.exists_cutArc F hl hr hx hF
    exact ⟨a.cutArc F p,Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩,hp⟩

end Wormholes.SmoothOne.ChartArc
