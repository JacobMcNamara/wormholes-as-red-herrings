module

public import Wormholes.SmoothArcComponent
public import Wormholes.SmoothCuts
public import Wormholes.SmoothChartsLocal

/-!
# Finite decomposition into the connected regions between cuts
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

/-- A finite family of distinct open intervals, with all endpoints in the cut set.
Each interval has an embedded compact closure. -/
structure Decomposition (M : Type*) [TopologicalSpace M] where
  cuts : Finset M
  regions : Finset (Set M)
  valid : ∀ r ∈ regions, ∃ a : ChartArc M, a.Piece (↑cuts) ∧ a.middle = r
  covers : ∀ x ∉ cuts, ∃ r ∈ regions, x ∈ r

namespace Decomposition

variable (D : Decomposition M)

/-- Pick one parametrization for each region, independently of all choices of charts. -/
def arc (r : D.regions) := (D.valid r.val r.property).choose

theorem piece (r : D.regions) : (D.arc r).Piece (↑D.cuts) :=
  (D.valid r.val r.property).choose_spec.1

@[simp] theorem middle (r : D.regions) : (D.arc r).middle = r.val :=
  (D.valid r.val r.property).choose_spec.2

theorem free {r : Set M} (hr : r ∈ D.regions) : r ⊆ (↑D.cuts : Set M)ᶜ := by
  obtain ⟨a,ha,rfl⟩ := D.valid _ hr
  exact ha.clear

theorem complement : (⋃ r ∈ D.regions, r) = (↑D.cuts : Set M)ᶜ := by
  ext x
  simp only [mem_iUnion,mem_compl_iff,Finset.mem_coe]
  exact ⟨fun ⟨_,hr,hx⟩ => D.free hr hx,fun hx => by
    obtain ⟨r,hr,hxr⟩ := D.covers x hx
    exact ⟨r,hr,hxr⟩⟩

variable [T2Space M]

theorem component {r : Set M} (hr : r ∈ D.regions) {x : M} (hx : x ∈ r) :
    connectedComponentIn (↑D.cuts : Set M)ᶜ x = r := by
  obtain ⟨a,ha,rfl⟩ := D.valid _ hr
  exact ha.component hx

theorem unique {x : M} (hx : x ∉ D.cuts) : ∃! r, r ∈ D.regions ∧ x ∈ r := by
  obtain ⟨r,hr,hxr⟩ := D.covers x hx
  exact ⟨r,⟨hr,hxr⟩,fun _ hs => (D.component hs.1 hs.2).symm.trans (D.component hr hxr)⟩

theorem mem_of_piece {a : ChartArc M} (ha : a.Piece (↑D.cuts)) :
    a.middle ∈ D.regions := by
  obtain ⟨x,hx⟩ := a.middle_nonempty
  obtain ⟨r,hr,hxr⟩ := D.covers x (ha.clear hx)
  rwa [← ha.component hx,D.component hr hxr]

theorem compact_closure (r : D.regions) : closure r.val = Set.range (D.arc r).path := by
  rw [← (D.arc r).closure_middle,D.middle]

theorem same_cuts {D' : Decomposition M} (h : D.cuts = D'.cuts) :
    D.regions = D'.regions := by
  ext r
  constructor
  · intro hr
    obtain ⟨a,ha,rfl⟩ := D.valid _ hr
    apply D'.mem_of_piece
    rwa [← h]
  · intro hr
    obtain ⟨a,ha,rfl⟩ := D'.valid _ hr
    apply D.mem_of_piece
    rwa [h]

end Decomposition

namespace ChartArc

def cutsOf (S : Finset (ChartArc M)) (D : Finset M) :=
  D ∪ (S.image left ∪ S.image right)

theorem ends_mem {S : Finset (ChartArc M)} (D : Finset M) {a : ChartArc M} (ha : a ∈ S) :
    a.left ∈ cutsOf S D ∧ a.right ∈ cutsOf S D :=
  ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem left ha)),
   Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem right ha))⟩

theorem piece_of_subdivision (a : ChartArc M) (F : Finset M) {b : ChartArc M}
    (hb : b ∈ a.subdivision F) : b.Piece (↑F) := by
  obtain ⟨hl,hr,hd,_⟩ := a.subdivision_spec F hb
  exact ⟨hl,hr,fun _ hx => Set.disjoint_left.mp hd hx⟩

def decompose (S : Finset (ChartArc M)) (D : Finset M)
    (h : ∀ x, ∃ a ∈ S, x ∈ interior (Set.range a.path)) : Decomposition M where
  cuts := cutsOf S D
  regions := (S.biUnion fun a => a.subdivision (cutsOf S D)).image middle
  valid := by
    intro r hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hb
    exact ⟨b,a.piece_of_subdivision _ ha,rfl⟩
  covers := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := h x
    obtain ⟨hl,hr⟩ := ends_mem D ha
    have hm : x ∈ (⋃ b ∈ a.subdivision (cutsOf S D), b.middle) := by
      rw [a.subdivision_cover _ hl hr]
      exact ⟨interior_subset hx',hx⟩
    simp only [mem_iUnion] at hm
    obtain ⟨b,hb,hxb⟩ := hm
    exact ⟨_,Finset.mem_image_of_mem middle (Finset.mem_biUnion.mpr ⟨a,ha,hb⟩),hxb⟩

end ChartArc

theorem exists_decomposition [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [CompactSpace M] (D : Finset M) : ∃ P : Decomposition M, D ⊆ P.cuts := by
  obtain ⟨S,hS⟩ := finite_chartArc_cover M
  exact ⟨ChartArc.decompose S D hS,Finset.subset_union_left⟩

end Wormholes.SmoothOne
