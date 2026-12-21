module

public import Wormholes.GermXStructurePiece
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing after identifying the underlying regions

Only the regions and their overlap have to be identified with pieces of
a common ambient space. Pulling back by the inverse identifications puts
the 𝓧-structures on these pieces. They agree on the overlap because the given
maps preserve the 𝓧-structure on the gluing locus.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open CategoryTheory CategoryTheory.Limits Set

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {A B D : StructuredRegion action}
  {i : I} {s t v : Set (X i)} {hs : IsCompact s} {ht : IsCompact t} {hv : IsCompact v}

theorem transport_restrict (a : D ⟶ A) (l : v ⊆ s)
    (f : A.region ≅ Region.piece admissibility s hs) (k : D.region ≅ Region.piece admissibility v hv)
    (ha : a.val ≫ f.hom = k.hom ≫ Region.incl l) :
    (action.pull f.inv A.xStructure : SectionGerm (sheaves i) s).restrict l =
      action.pull k.inv D.xStructure := by
  have h : k.inv ≫ a.val = Region.incl l ≫ f.inv := by
    rw [← cancel_mono f.hom, Category.assoc, ha, k.inv_hom_id_assoc,
      Category.assoc, f.inv_hom_id, Category.comp_id]
  refine (action.restrict (hs := hv) (ht := hs) l (action.pull f.inv A.xStructure)).symm.trans ?_
  rw [← action.comp, ← h, action.comp, a.property]

theorem transport_incl_iff (f : A.region ≅ Region.piece admissibility s hs) (l : s ⊆ t)
    (z : SectionGerm (sheaves i) t) :
    action.pull (f.hom ≫ Region.incl (ht := ht) l) z = A.xStructure ↔
      z.restrict l = action.pull f.inv A.xStructure := by
  erw [action.comp, action.restrict]
  constructor
  · intro h
    erw [← h, ← action.comp, f.inv_hom_id, action.identity]
  · intro h
    erw [h, ← action.comp, f.hom_inv_id, action.identity]

/-- The glued 𝓧-structure is uniquely determined by the prescribed geometric
identifications of the two input regions with the pieces of the union. -/
theorem transport_glue [T2Space (X i)] (a : D ⟶ A) (b : D ⟶ B)
    (l : v ⊆ s) (r : v ⊆ t) (e : s ∩ t = v)
    (f : A.region ≅ Region.piece admissibility s hs) (g : B.region ≅ Region.piece admissibility t ht)
    (k : D.region ≅ Region.piece admissibility v hv)
    (ha : a.val ≫ f.hom = k.hom ≫ Region.incl l)
    (hb : b.val ≫ g.hom = k.hom ≫ Region.incl r) :
    ∃! z : SectionGerm (sheaves i) (s ∪ t),
      ∃ (x : A ⟶ piece action (hs.union ht) z) (y : B ⟶ piece action (hs.union ht) z),
        x.val = f.hom ≫ Region.incl subset_union_left ∧
        y.val = g.hom ≫ Region.incl subset_union_right ∧ IsPushout a b x y := by
  subst v
  have he := (transport_restrict a l f k ha).trans (transport_restrict b r g k hb).symm
  obtain ⟨z,⟨hzs,hzt⟩,uniq⟩ :=
    SectionGerm.existsUnique_gluing (F := sheaves i) (S := s) (T := t) hs ht
      (action.pull f.inv A.xStructure) (action.pull g.inv B.xStructure) he
  have det (w : SectionGerm (sheaves i) (s ∪ t))
      (hl : action.pull (f.hom ≫ Region.incl (ht := hs.union ht) subset_union_left) w = A.xStructure)
      (hr : action.pull (g.hom ≫ Region.incl (ht := hs.union ht) subset_union_right) w = B.xStructure) :
      w = z :=
    uniq w ⟨(transport_incl_iff (ht := hs.union ht) f _ w).mp hl,
      (transport_incl_iff (ht := hs.union ht) g _ w).mp hr⟩
  let x : A ⟶ piece action (hs.union ht) z :=
    ⟨f.hom ≫ Region.incl subset_union_left,
      (transport_incl_iff (ht := hs.union ht) f _ z).mpr hzs⟩
  let y : B ⟶ piece action (hs.union ht) z :=
    ⟨g.hom ≫ Region.incl subset_union_right,
      (transport_incl_iff (ht := hs.union ht) g _ z).mpr hzt⟩
  refine ⟨z, ⟨x,y,rfl,rfl,lift_pushout ?_ det⟩, ?_⟩
  · have h := Region.pushout (admissibility := admissibility) (hs := hs) (ht := ht) (hu := hs.union ht)
      (hv := hv) subset_union_left subset_union_right rfl l r rfl
    exact h.of_iso' k f g (Iso.refl _) ha.symm hb.symm
      (Category.comp_id x.val).symm (Category.comp_id y.val).symm
  · rintro w ⟨p,q,hp,hq,_⟩
    apply det
    · rw [← hp]
      exact p.property
    · rw [← hq]
      exact q.property

end Wormholes.Spatial.Germ.StructuredRegion
