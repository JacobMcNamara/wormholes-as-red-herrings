module

public import Wormholes.SpatialBoundaryCoequalizer
public import Wormholes.SpatialGluingAlongUnion

/-!
# Identifying the two pairs of boundaries of a disjoint union

One can glue the incoming and outgoing copies separately on
each summand, or interchange the two copies before gluing.
In the latter case one identification joins the two regions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryCoequalizer

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B : Boundary.{w} Component} {componentFunctor : Component ⥤ E} {M N : E}

def pair {a b : ComponentMaps componentFunctor A M} {c d : ComponentMaps componentFunctor B N}
    (p : BoundaryCoequalizer a b)
    (q : BoundaryCoequalizer c d) (u : UnionCone M N) (v : UnionCone p.apex q.apex) :
    BoundaryCoequalizer (join componentFunctor (post componentFunctor a u.leftMap)
      (post componentFunctor c u.rightMap))
      (join componentFunctor (post componentFunctor b u.leftMap) (post componentFunctor d u.rightMap)) where
  apex := v.apex
  map := u.desc (p.map ≫ v.leftMap) (q.map ≫ v.rightMap)
  match_ends := by
    simp only [post_join, join_eq, ← post_comp, UnionCone.desc_left, UnionCone.desc_right]
    exact ⟨p.comm v.leftMap,q.comm v.rightMap⟩
  universal := by
    intro T f hf
    simp only [post_join, join_eq, ← post_comp] at hf
    obtain ⟨g,hg,_⟩ := p.universal (u.leftMap ≫ f) hf.1
    obtain ⟨k,hk,_⟩ := q.universal (u.rightMap ≫ f) hf.2
    obtain ⟨w,⟨wl,wr⟩,_⟩ := v.universal g k
    refine ⟨w,?_,?_⟩
    · apply u.ext
      · rw [← Category.assoc, UnionCone.desc_left, Category.assoc, wl, hg]
      · rw [← Category.assoc, UnionCone.desc_right, Category.assoc, wr, hk]
    · intro z hz
      apply v.ext
      · apply p.ext
        rw [wl, hg, ← hz, ← Category.assoc u.leftMap, UnionCone.desc_left, Category.assoc]
      · apply q.ext
        rw [wr, hk, ← hz, ← Category.assoc u.rightMap, UnionCone.desc_right, Category.assoc]

def cross {a b : ComponentMaps componentFunctor A M} {c d : ComponentMaps componentFunctor A N}
    (p : UnionCone M N)
    (q : BoundaryCoequalizer (join componentFunctor (post componentFunctor c p.rightMap)
      (post componentFunctor a p.leftMap))
      (join componentFunctor (post componentFunctor b p.leftMap) (post componentFunctor d p.rightMap))) :
    BoundaryPushout (join componentFunctor b a) (join componentFunctor c d) where
  apex := q.apex
  leftMap := p.leftMap ≫ q.map
  rightMap := p.rightMap ≫ q.map
  match_ends := by
    have he := q.match_ends
    simp only [post_join, join_eq, ← post_comp] at he ⊢
    exact ⟨he.1.symm,he.2⟩
  universal := by
    intro T f g h
    rw [post_join, post_join, join_eq] at h
    obtain ⟨u,⟨ul,ur⟩,_⟩ := p.universal f g
    obtain ⟨w,hw,_⟩ := q.universal u (by
      simp only [post_join, join_eq, ← post_comp, ul, ur]
      exact ⟨h.1.symm,h.2⟩)
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · rw [Category.assoc,hw,ul]
    · rw [Category.assoc,hw,ur]
    · rintro z ⟨zl,zr⟩
      apply q.ext
      rw [hw]
      apply p.ext
      · rw [← Category.assoc,zl,ul]
      · rw [← Category.assoc,zr,ur]

end Wormholes.Spatial.Germ.Outward.BoundaryCoequalizer
