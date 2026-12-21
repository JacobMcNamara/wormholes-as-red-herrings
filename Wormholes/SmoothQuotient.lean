module

public import Wormholes.SmoothGlueBase
public import Mathlib.Topology.Maps.Proper.Basic

/-! # The topological quotient identifying two points -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.TwoPointQuotient

open Set Topology
open scoped Classical

variable {M : Type*}

/-- The equivalence relation that identifies `a` and `b` and nothing else. -/
def relation (a b : M) : Setoid M where
  r x y := x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  iseqv := ⟨fun _ => Or.inl rfl, by grind, by grind⟩

/-- The quotient equipped with the final topology of its projection. -/
abbrev Space (a b : M) := Quotient (relation a b)

def map (a b : M) : M → Space a b := Quotient.mk (relation a b)

theorem map_eq (a b x y : M) :
    map a b x = map a b y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  Quotient.eq

theorem onto (a b : M) : Function.Surjective (map a b) := Quotient.mk_surjective

variable [TopologicalSpace M]

theorem quotientMap (a b : M) : IsQuotientMap (map a b) :=
  isQuotientMap_quotient_mk'

theorem continuous_map (a b : M) : Continuous (map a b) :=
  (quotientMap a b).continuous

omit [TopologicalSpace M] in
theorem saturation (a b : M) (s : Set M) :
    map a b ⁻¹' (map a b '' s) =
      s ∪ (if b ∈ s then {a} else ∅) ∪ (if a ∈ s then {b} else ∅) := by
  ext x
  simp only [mem_preimage,mem_image,map_eq]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp only [ha,hb,ite_true,ite_false,union_empty,mem_union,mem_singleton_iff] <;>
    constructor
  all_goals
    first
    | rintro ⟨y,hy,h⟩
      rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> subst_vars <;> tauto
    | intro h
      first
      | rcases h with (h | rfl) | rfl
        · exact ⟨x,h,Or.inl rfl⟩
        · exact ⟨b,hb,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
        · exact ⟨a,ha,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      | rcases h with h | rfl
        · exact ⟨x,h,Or.inl rfl⟩
        · first
          | exact ⟨a,ha,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
          | exact ⟨b,hb,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
      | exact ⟨x,h,Or.inl rfl⟩

theorem closed_map [T2Space M] (a b : M) : IsClosedMap (map a b) := by
  intro s hs
  apply (quotientMap a b).isClosed_preimage.mp
  rw [saturation]
  have ha : IsClosed (if b ∈ s then ({a} : Set M) else ∅) := by
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_empty
  have hb : IsClosed (if a ∈ s then ({b} : Set M) else ∅) := by
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_empty
  exact (hs.union ha).union hb

theorem proper_map [T2Space M] (a b : M) : IsProperMap (map a b) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨continuous_map a b,closed_map a b,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto a b y
  apply Set.Finite.isCompact
  apply (Set.finite_singleton x |>.insert a |>.insert b).subset
  intro z hz
  have hz' := (map_eq a b z x).mp hz
  rcases hz' with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

instance [T2Space M] (a b : M) : T2Space (Space a b) := by
  apply t2_iff_isClosed_diagonal.mpr
  have hp := (proper_map a b).prodMap (proper_map a b)
  have hq := hp.isClosedMap.isQuotientMap hp.continuous ((onto a b).prodMap (onto a b))
  apply hq.isClosed_preimage.mp
  have he : Prod.map (map a b) (map a b) ⁻¹' diagonal (Space a b) =
      diagonal M ∪ {(a,b)} ∪ {(b,a)} := by
    ext ⟨x,y⟩
    simp only [mem_preimage,mem_diagonal_iff,Prod.map_apply,map_eq,mem_union,
      mem_singleton_iff,Prod.mk.injEq]
    tauto
  rw [he]
  exact (isClosed_diagonal.union isClosed_singleton).union isClosed_singleton

instance [CompactSpace M] (a b : M) : CompactSpace (Space a b) :=
  inferInstanceAs (CompactSpace (Quotient (relation a b)))

instance [Finite (ConnectedComponents M)] (a b : M) :
    Finite (ConnectedComponents (Space a b)) :=
  Finite.of_surjective (continuous_map a b).connectedComponentsMap
    ((continuous_map a b).connectedComponentsMap_surjective (onto a b))

end Wormholes.SmoothOne.TwoPointQuotient
