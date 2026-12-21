module

public import Wormholes.SpatialGluingFourRegions

/-!
# Gluing two disjoint unions along three common boundaries

Maps from the resulting region are determined by their restrictions
to the original four regions, with one compatibility equation on
each common boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ChainCone

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {A B : Boundary.{w} Component} {M N Q S : E}
  {a : ComponentMaps componentFunctor A M} {b c : ComponentMaps componentFunctor A N}
    {d e : ComponentMaps componentFunctor A Q} {f : ComponentMaps componentFunctor A S}

def parallel (x : UnionCone Q M) (y : UnionCone N S)
    {u : ComponentMaps componentFunctor B x.apex} {v : ComponentMaps componentFunctor B y.apex}
      (z : BoundaryPushout u v)
    (h : ∀ {T : E} (p : x.apex ⟶ T) (q : y.apex ⟶ T),
      post componentFunctor u p = post componentFunctor v q ↔
        post componentFunctor a (x.rightMap ≫ p) = post componentFunctor b (y.leftMap ≫ q) ∧
        post componentFunctor c (y.leftMap ≫ q) = post componentFunctor d (x.leftMap ≫ p) ∧
        post componentFunctor e (x.leftMap ≫ p) = post componentFunctor f (y.rightMap ≫ q)) :
    ChainCone a b c d e f where
  apex := z.apex
  firstMap := x.rightMap ≫ z.leftMap
  secondMap := y.leftMap ≫ z.rightMap
  thirdMap := x.leftMap ≫ z.leftMap
  fourthMap := y.rightMap ≫ z.rightMap
  first := ((h _ _).mp z.match_ends).1
  middle := ((h _ _).mp z.match_ends).2.1
  last := ((h _ _).mp z.match_ends).2.2
  universal p q r s hp hq hr := by
    obtain ⟨g,⟨hgl,hgr⟩,_⟩ := x.universal r p
    obtain ⟨k,⟨hkl,hkr⟩,_⟩ := y.universal q s
    have hm : post componentFunctor u g = post componentFunctor v k := by
      apply (h g k).mpr
      rw [hgr, hkl, hgl, hkr]
      exact ⟨hp,hq,hr⟩
    obtain ⟨w,⟨hwl,hwr⟩,hw⟩ := z.universal g k hm
    refine ⟨w, ?_, ?_⟩
    · simp only [Category.assoc, hwl, hwr, hgl, hgr, hkl, hkr, and_self]
    · rintro t ⟨ht₁,ht₂,ht₃,ht₄⟩
      apply hw
      simp only [Category.assoc] at ht₁ ht₂ ht₃ ht₄
      exact ⟨x.ext (ht₃.trans hgl.symm) (ht₁.trans hgr.symm),
        y.ext (ht₂.trans hkl.symm) (ht₄.trans hkr.symm)⟩

end Wormholes.Spatial.Germ.Outward.ChainCone
