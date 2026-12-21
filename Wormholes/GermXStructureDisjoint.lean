module

public import Wormholes.GermXStructureEmpty
public import Wormholes.GermXStructurePiece
public import Wormholes.SpatialGluingAndUnion

/-!
# Disjoint compact regions with prescribed 𝓧-structures

The intersection is empty, so the germs of 𝓧-structures agree there
and glue uniquely on the union. The pushout along the intersection
is a coproduct.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open CategoryTheory Set

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} (action : Action admissibility sheaves)
  {i : I} [T2Space (X i)] {s t : Set (X i)}

def disjointUnion (hs : IsCompact s) (ht : IsCompact t) (hd : Disjoint s t)
    (x : SectionGerm (sheaves i) s) (y : SectionGerm (sheaves i) t) :
    Outward.UnionCone (piece action hs x) (piece action ht y) where
  apex := piece action (hs.union ht) (SectionGerm.glueDisjoint hs ht hd x y)
  leftMap := incl subset_union_left (SectionGerm.glueDisjoint_left hs ht hd x y)
  rightMap := incl subset_union_right (SectionGerm.glueDisjoint_right hs ht hd x y)
  universal := by
    intro T f g
    let d := x.restrict (inter_subset_left (t := t))
    let D := piece action (hs.inter ht) d
    have h : y.restrict inter_subset_right = d := (SectionGerm.agree_disjoint hd x y).symm
    let a : D ⟶ piece action hs x := incl inter_subset_left rfl
    let b : D ⟶ piece action ht y := incl inter_subset_right h
    have he : a ≫ f = b ≫ g :=
      (initial D (disjoint_iff_inter_eq_empty.mp hd) T).2.elim _ _
    have p := pushout (action := action) (hv := hs.inter ht) (hs := hs) (ht := ht) (hu := hs.union ht)
      subset_union_left subset_union_right rfl inter_subset_left inter_subset_right rfl
      (SectionGerm.glueDisjoint_left hs ht hd x y)
      (SectionGerm.glueDisjoint_right hs ht hd x y) rfl h
    exact ⟨p.desc f g he,⟨p.inl_desc f g he,p.inr_desc f g he⟩,
      fun _ h' => p.hom_ext (h'.1.trans (p.inl_desc f g he).symm)
        (h'.2.trans (p.inr_desc f g he).symm)⟩

end Wormholes.Spatial.Germ.StructuredRegion
