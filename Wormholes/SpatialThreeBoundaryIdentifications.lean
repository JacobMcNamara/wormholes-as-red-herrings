module

public import Wormholes.SpatialCylinderMatching
public import Wormholes.SpatialGluingAlongUnion

/-!
# Three boundary identifications in a chain of four regions

Group the four regions in two disjoint unions. Gluing along the
three common boundaries imposes precisely the same equations as
the three successive pushouts.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ChainCone

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
    {A : Boundary.{w} Component}
  {M N Q S : E} {a : ComponentMaps componentFunctor A M} {b c : ComponentMaps componentFunctor A N}
    {d e : ComponentMaps componentFunctor A Q}
  {f : ComponentMaps componentFunctor A S} (p : ChainCone a b c d e f) (x : UnionCone Q M) (y : UnionCone N S)
  (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

def assemble (p : ChainCone a b c d e f) (x : UnionCone Q M) (y : UnionCone N S)
    (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor) : BoundaryPushout (forgetArrow.chainOut
      a d e x) (forgetArrow.chainIn b c f y) where
  apex := p.apex
  leftMap := x.desc p.thirdMap p.firstMap
  rightMap := y.desc p.secondMap p.fourthMap
  match_ends := by
    rw [forgetArrow.matching_iff, UnionCone.desc_right, UnionCone.desc_left, UnionCone.desc_left,
      UnionCone.desc_right]
    exact ⟨p.first,p.middle,p.last⟩
  universal u v h := by
    obtain ⟨h₁,h₂,h₃⟩ := (forgetArrow.matching_iff x y u v).mp h
    obtain ⟨w,⟨wi,wj,wk,wl⟩,hw⟩ :=
      p.universal (x.rightMap ≫ u) (y.leftMap ≫ v) (x.leftMap ≫ u) (y.rightMap ≫ v) h₁ h₂ h₃
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · apply x.ext
      · rw [← Category.assoc, UnionCone.desc_left, wk]
      · rw [← Category.assoc, UnionCone.desc_right, wi]
    · apply y.ext
      · rw [← Category.assoc, UnionCone.desc_left, wj]
      · rw [← Category.assoc, UnionCone.desc_right, wl]
    · rintro t ⟨ht,hv⟩
      apply hw
      rw [← ht, ← hv]
      simp only [← Category.assoc, UnionCone.desc_left, UnionCone.desc_right, and_self]

theorem assemble_firstMap : x.rightMap ≫ (p.assemble x y forgetArrow).leftMap = p.firstMap := x.desc_right _ _
theorem assemble_secondMap : y.leftMap ≫ (p.assemble x y forgetArrow).rightMap = p.secondMap := y.desc_left _ _
theorem assemble_k : x.leftMap ≫ (p.assemble x y forgetArrow).leftMap = p.thirdMap := x.desc_left _ _
theorem assemble_fourthMap : y.rightMap ≫ (p.assemble x y forgetArrow).rightMap = p.fourthMap := y.desc_right _ _

end Wormholes.Spatial.Germ.Outward.ChainCone
