module

public import Wormholes.SpatialGluingFourRegions

/-!
# Gluing the two middle regions first

Gluing the outer regions to this pushout gives the universal
property for the whole chain of four regions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v g h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type g} [Category.{h} E]
  {A : Boundary.{w} Component} {componentFunctor : Component ⥤ E} {M N Q S : E}
  {a : ComponentMaps componentFunctor A M} {b c : ComponentMaps componentFunctor A N}
    {d e : ComponentMaps componentFunctor A Q} {f : ComponentMaps componentFunctor A S}

def ChainCone.iterated (x : BoundaryPushout c d) (y : BoundaryPushout a (post componentFunctor b x.leftMap))
    (z : BoundaryPushout (post componentFunctor (post componentFunctor e x.rightMap) y.rightMap) f) :
      ChainCone a b c d e f where
  apex := z.apex
  firstMap := y.leftMap ≫ z.leftMap
  secondMap := x.leftMap ≫ y.rightMap ≫ z.leftMap
  thirdMap := x.rightMap ≫ y.rightMap ≫ z.leftMap
  fourthMap := z.rightMap
  first := by
    rw [post_comp b x.leftMap]
    exact y.comm z.leftMap
  middle := x.comm _
  last := by
    rw [post_comp e x.rightMap, post_comp _ y.rightMap]
    exact z.match_ends
  universal := by
    intro T p q r s hp hq hr
    obtain ⟨u,⟨hu,hv⟩,_⟩ := x.universal q r hq
    obtain ⟨v,⟨hl,hm⟩,_⟩ := y.universal p u (by rw [← post_comp, hu, hp])
    obtain ⟨w,⟨hw,hs⟩,_⟩ := z.universal v s (by rw [← post_comp, hm, ← post_comp, hv, hr])
    refine ⟨w, ⟨?_,?_,?_,hs⟩,?_⟩
    · rw [Category.assoc,hw,hl]
    · rw [Category.assoc,Category.assoc,hw,hm,hu]
    · rw [Category.assoc,Category.assoc,hw,hm,hv]
    · rintro g ⟨gp,gq,gr,gs⟩
      apply z.ext _ (gs.trans hs.symm)
      rw [hw]
      apply y.ext
      · rw [← Category.assoc,gp,hl]
      · rw [hm]
        apply x.ext
        · rw [← Category.assoc y.rightMap, ← Category.assoc,gq,hu]
        · rw [← Category.assoc y.rightMap, ← Category.assoc,gr,hv]

end Wormholes.Spatial.Germ.Outward
