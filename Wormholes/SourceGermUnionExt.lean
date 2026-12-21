module

public import Wormholes.SourceGermAgree
public import Wormholes.SourcePatchPushout
public import Wormholes.SourceShrinkPair

/-!
# Equality of maps of germs along a union of subsets

Choose open neighborhoods witnessing agreement on each subset. Their
union is a common domain, and the pushout for the ambient 𝓧-manifold on
those opens identifies the restricted maps there.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Y : sources.GermRep}
  {M : sources.XManifold} {K L : Set M.base.space}

theorem union_ext {f g : (germs sources).obj (onSet M (K ∪ L)) ⟶ (germs sources).obj Y}
    (hK : sub M (Set.subset_union_left : K ⊆ K ∪ L) ≫ f = sub M Set.subset_union_left ≫ g)
    (hL : sub M (Set.subset_union_right : L ⊆ K ∪ L) ≫ f = sub M Set.subset_union_right ≫ g) :
    f = g := by
  obtain ⟨p,rfl⟩ := Chart.exists_rep f
  obtain ⟨q,rfl⟩ := Chart.exists_rep g
  rw [← p.restrict_germ, ← q.restrict_germ] at hK hL
  obtain ⟨U,hu,a,b,eu⟩ := (Chart.germ_eq_iff _ _).mp hK
  obtain ⟨V,hv,c,d,ev⟩ := (Chart.germ_eq_iff _ _).mp hL
  refine p.equal_of_agree q (U := U ⊔ V) (Set.union_subset_union hu hv)
    (sup_le a c) (sup_le b d) ?_
  apply (part_pushout M U V).hom_ext
  · rw [withinOpen_comp_assoc, withinOpen_comp_assoc]
    exact eu
  · rw [withinOpen_comp_assoc, withinOpen_comp_assoc]
    exact ev

section
variable {descentLevel : DescentLevel} {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {Y : sources.GermRep}
  {M : sources.XManifold} {K L : Set M.base.space}

theorem disjoint_union_ext (hk : IsCompact K) (hl : IsCompact L) (hd : K ∩ L = ∅)
    {f g : (germs sources).obj (onSet M (K ∪ L)) ⟶ (germs sources).obj Y}
    (hK : sub M (Set.subset_union_left : K ⊆ K ∪ L) ≫ f = sub M Set.subset_union_left ≫ g)
    (hL : sub M (Set.subset_union_right : L ⊆ K ∪ L) ≫ f = sub M Set.subset_union_right ≫ g) :
    f = g := by
  obtain ⟨p,rfl⟩ := Chart.exists_rep f
  obtain ⟨q,rfl⟩ := Chart.exists_rep g
  rw [← p.restrict_germ, ← q.restrict_germ] at hK hL
  obtain ⟨U,hu,a,b,eu⟩ := (Chart.germ_eq_iff _ _).mp hK
  obtain ⟨V,hv,c,d,ev⟩ := (Chart.germ_eq_iff _ _).mp hL
  obtain ⟨P,Q,k,l,up,vq,dis⟩ := shrink_pair hk hl U V ⊥ hu hv (by rw [hd]; exact Set.empty_subset _)
  refine p.equal_of_agree q (U := P ⊔ Q) (Set.union_subset_union k l)
    (sup_le (up.trans a) (vq.trans c)) (sup_le (up.trans b) (vq.trans d)) ?_
  apply (part_disjoint M P Q dis).hom_ext
  · have h := congrArg (fun z => withinOpen M up ≫ z) eu
    simp only [withinOpen_comp_assoc] at h ⊢
    exact h
  · have h := congrArg (fun z => withinOpen M vq ≫ z) ev
    simp only [withinOpen_comp_assoc] at h ⊢
    exact h

end

end Wormholes.Source.SmoothStack.GermRep
