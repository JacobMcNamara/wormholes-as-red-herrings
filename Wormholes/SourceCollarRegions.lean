module

public import Wormholes.SourceGermCutFrontier

/-!
# Separating finitely many ends and removing their collars
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.CollarRegions

open Set
variable {Y ι : Type*}
  {X U : Set Y} {D B C S : ι → Set Y}


def rest (D : ι → Set Y) (i : ι) := ⋃ j : {j // j ≠ i}, D j.val

theorem rest_le (i : ι) : rest D i ⊆ ⋃ j, D j :=
  iUnion_subset fun j => subset_iUnion D j.val

theorem expand (i : ι) : U ∪ ⋃ j, D j = (U ∪ rest D i) ∪ D i := by
  rw [union_assoc]
  apply congrArg (U ∪ ·)
  refine Subset.antisymm (iUnion_subset fun j => ?_) (union_subset (rest_le i) (subset_iUnion D i))
  by_cases h : j = i
  · exact h ▸ subset_union_right
  · exact (subset_iUnion (fun k : {k // k ≠ i} => D k.val) ⟨j,h⟩).trans subset_union_left

theorem rest_disjoint (h : Pairwise fun i j => Disjoint (D i) (D j)) (i : ι) :
    Disjoint (D i) (rest D i) := by
  apply disjoint_iUnion_right.mpr
  exact fun j => h j.property.symm

variable [TopologicalSpace Y] [T2Space Y] [Finite ι]

/-- Closed avoidance sets, including the old entry, with disjoint complements. -/
theorem separate (hu : IsClosed U) (hc : ∀ i, IsCompact (D i))
    (he : Disjoint U (⋃ i, D i)) (hd : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ V : ι → Set Y, (∀ i, IsClosed (V i)) ∧
      (∀ i, Disjoint (V i) (D i)) ∧ (∀ i, U ∪ rest D i ⊆ V i) ∧
      Pairwise fun i j => Disjoint (V i)ᶜ (V j)ᶜ := by
  have aux (i j : ι) : ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ D i ⊆ A ∧ D j ⊆ B ∧
      (i ≠ j → Disjoint A B) := by
    by_cases h : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun e => (e h).elim⟩
    · obtain ⟨a,b,ha,hb,hi,hj,hab⟩ := SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd h)
      exact ⟨a,b,ha,hb,hi,hj,fun _ => hab⟩
  choose A B ha hb hi hj hab using aux
  let W (i : ι) := Uᶜ ∩ ⋂ j, A i j ∩ B j i
  have hw (i : ι) : IsOpen (W i) :=
    hu.isOpen_compl.inter (isOpen_iInter_of_finite fun j => (ha i j).inter (hb j i))
  have hsub (i : ι) : D i ⊆ W i := by
    intro x hx
    exact ⟨fun h => disjoint_left.mp he h (mem_iUnion.mpr ⟨i,hx⟩),
      mem_iInter.mpr fun j => ⟨hi i j hx,hj j i hx⟩⟩
  have hh : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j e
    exact (hab i j e).mono (fun _ hx => (mem_iInter.mp hx.2 j).1)
      (fun _ hx => (mem_iInter.mp hx.2 i).2)
  refine ⟨fun i => (W i)ᶜ,fun i => (hw i).isClosed_compl,fun i =>
    disjoint_left.mpr fun _ hx hy => hx (hsub i hy),?_,?_⟩
  · intro i x hx hw'
    rcases hx with h|h
    · exact hw'.1 h
    obtain ⟨j,hj'⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hh j.property) (hsub _ hj') hw'
  · simpa only [compl_compl] using hh

omit [T2Space Y] in
theorem compact_rest (hc : ∀ i, IsCompact (D i)) (i : ι) : IsCompact (rest D i) :=
  isCompact_iUnion fun j => hc j.val

end Wormholes.Source.SmoothStack.GermRep.CollarRegions
