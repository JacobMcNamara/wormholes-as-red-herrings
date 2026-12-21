module

public import Wormholes.GermXStructurePiece
public import Wormholes.GermPatchGerm

/-!
# Gluing two compact regions in a common ambient space

If the germs of 𝓧-structures agree near the intersection, locality
gives a germ on the union. The two inclusions into the union then
give a pushout for germs of 𝓧-preserving maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open Filter
open scoped Topology

open CategoryTheory CategoryTheory.Limits Set
universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {A B C D : StructuredRegion action}
  {i : I} {s t u v : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
  {hu : IsCompact u} {hv : IsCompact v}
  {x : SectionGerm (sheaves i) s} {y : SectionGerm (sheaves i) t}
  {z : SectionGerm (sheaves i) u} {d : SectionGerm (sheaves i) v}

variable [T2Space (X i)]

theorem glue (action : Action admissibility sheaves) (hs : IsCompact s) (ht : IsCompact t)
    (x : SectionGerm (sheaves i) s) (y : SectionGerm (sheaves i) t)
    (he : x.restrict inter_subset_left = y.restrict inter_subset_right) :
    ∃! z : SectionGerm (sheaves i) (s ∪ t),
      ∃ (hl : z.restrict subset_union_left = x) (hr : z.restrict subset_union_right = y),
      IsPushout
        (incl (action := action) (hs := hs.inter ht) (ht := hs) inter_subset_left (y := x) rfl)
        (incl (ht := ht) inter_subset_right he.symm)
        (incl (ht := hs.union ht) subset_union_left hl)
        (incl subset_union_right hr) := by
  obtain ⟨z,⟨hl,hr⟩,hz⟩ := SectionGerm.existsUnique_gluing hs ht x y he
  refine ⟨z,⟨hl,hr,?_⟩,?_⟩
  · exact pushout _ _ rfl _ _ rfl hl hr rfl he.symm
  · rintro w ⟨h,k,_⟩
    exact hz w ⟨h,k⟩

theorem restricted_pushout (action : Action admissibility sheaves) (hu : IsCompact u)
    (z : SectionGerm (sheaves i) u)
    (hs : IsCompact s) (ht : IsCompact t) (hv : IsCompact v)
    (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (a : v ⊆ s) (b : v ⊆ t) (h : s ∩ t = v) :
    IsPushout (incl (action := action) (hs := hv) (ht := hs) a (z.restrict_restrict l a))
      (incl (ht := ht) b (z.restrict_restrict r b))
      (incl (ht := hu) l (y := z) rfl) (incl r (y := z) rfl) :=
  pushout l r e a b h rfl rfl (z.restrict_restrict l a) (z.restrict_restrict r b)

end Wormholes.Spatial.Germ.StructuredRegion
