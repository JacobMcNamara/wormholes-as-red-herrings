module

public import Wormholes.SpatialGluingAlongUnion
public import Wormholes.SpatialKetBoundaryMaps

/-!
# Gluing the two ends of a ket bordism

The left interior has one ordinary end and one end transported by the
Hermitian structure. Agreement on the second common boundary is equivalent to agreement
before that transport. Thus gluing along both components at once has the same
universal property as gluing along them successively.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryPushout

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B : Boundary.{w} Component} {componentFunctor : Component ⥤ E} {hermitianData :
    Boundary.HermitianData Component}
  {M N Q : E} {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
  {c : ComponentMaps componentFunctor B N} {d : ComponentMaps componentFunctor A Q}
  (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor) (p : BoundaryPushout b c)
    (r : BoundaryPushout d (post componentFunctor a p.leftMap)) (w : UnionCone N Q)

def fork : BoundaryPushout (join componentFunctor b (forgetArrow.pullRhoInv A M a))
    (join componentFunctor (post componentFunctor c w.leftMap) (post componentFunctor (forgetArrow.pullRhoInv
      A Q d) w.rightMap)) where
  apex := r.apex
  leftMap := p.leftMap ≫ r.rightMap
  rightMap := w.desc (p.rightMap ≫ r.rightMap) r.leftMap
  match_ends := by
    rw [post_join, post_join, join_eq]
    constructor
    · rw [← post_comp, UnionCone.desc_left]
      exact p.comm r.rightMap
    · rw [← post_comp, UnionCone.desc_right, forgetArrow.post_pullRhoInv, forgetArrow.post_pullRhoInv, post_comp,
        r.match_ends]
  universal := by
    intro T u v hv
    rw [post_join, post_join, join_eq, ← post_comp, ← post_comp, forgetArrow.post_pullRhoInv,
      forgetArrow.post_pullRhoInv, (forgetArrow.pullRhoInv A T).injective.eq_iff] at hv
    obtain ⟨k,⟨kl,kr⟩,_⟩ := p.universal u (w.leftMap ≫ v) hv.1
    obtain ⟨z,⟨zl,zr⟩,_⟩ := r.universal (w.rightMap ≫ v) k (by rw [← post_comp, kl, hv.2])
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · rw [Category.assoc, zr, kl]
    · apply w.ext
      · rw [← Category.assoc, UnionCone.desc_left, Category.assoc, zr, kr]
      · rw [← Category.assoc, UnionCone.desc_right, zl]
    · rintro g ⟨gl,gr⟩
      apply r.ext
      · rw [zl, ← gr, ← Category.assoc w.rightMap, UnionCone.desc_right]
      · rw [zr]
        apply p.ext
        · rw [kl, ← Category.assoc, gl]
        · rw [kr, ← gr, ← Category.assoc w.leftMap, UnionCone.desc_left, Category.assoc]

@[simp] theorem fork_leftMap : w.leftMap ≫ (fork forgetArrow p r w).rightMap = p.rightMap ≫ r.rightMap :=
  w.desc_left _ _

@[simp] theorem fork_rightMap : w.rightMap ≫ (fork forgetArrow p r w).rightMap = r.leftMap :=
  w.desc_right _ _

end Wormholes.Spatial.Germ.Outward.BoundaryPushout
