module

public import Wormholes.SpatialGluingAndUnion

/-!
# Gluing along a disjoint union

Glue two pairs of regions separately. The coproduct of the two
pushouts satisfies the universal property for gluing along both
families of boundary components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h

variable {E : Type e} [Category.{h} E] {M N Q S T : E}

namespace UnionCone

def desc (i : UnionCone M Q) (p : M ⟶ T) (q : Q ⟶ T) : i.apex ⟶ T :=
  (i.universal p q).choose

theorem desc_left (i : UnionCone M Q) (p : M ⟶ T) (q : Q ⟶ T) :
    i.leftMap ≫ i.desc p q = p :=
  (i.universal p q).choose_spec.1.1

theorem desc_right (i : UnionCone M Q) (p : M ⟶ T) (q : Q ⟶ T) :
    i.rightMap ≫ i.desc p q = q :=
  (i.universal p q).choose_spec.1.2

end UnionCone

namespace BoundaryPushout

variable {Component : Type u} [Groupoid.{v} Component] {componentFunctor : Component ⥤ E}
  {A B : Boundary.{w} Component}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor A N}
    {c : ComponentMaps componentFunctor B Q} {d : ComponentMaps componentFunctor B S}
  (x : BoundaryPushout a b) (y : BoundaryPushout c d) (i : UnionCone M Q) (j : UnionCone N S)
  (k : UnionCone x.apex y.apex)

local notation "L" => i.desc (x.leftMap ≫ k.leftMap) (y.leftMap ≫ k.rightMap)
local notation "R" => j.desc (x.rightMap ≫ k.leftMap) (y.rightMap ≫ k.rightMap)

/-- Form a pushout on the joint boundary by taking the union of two pushouts. -/
def pair : BoundaryPushout (join componentFunctor (post componentFunctor a i.leftMap)
    (post componentFunctor c i.rightMap))
    (join componentFunctor (post componentFunctor b j.leftMap) (post componentFunctor d j.rightMap)) where
  apex := k.apex
  leftMap := L
  rightMap := R
  match_ends := by
    rw [post_join, post_join, join_eq]
    constructor
    · rw [← post_comp, ← post_comp, UnionCone.desc_left, UnionCone.desc_left]
      exact x.comm k.leftMap
    · rw [← post_comp, ← post_comp, UnionCone.desc_right, UnionCone.desc_right]
      exact y.comm k.rightMap
  universal := by
    intro T p q hp
    rw [post_join, post_join, join_eq] at hp
    obtain ⟨u,⟨ul,ur⟩,_⟩ := x.universal (i.leftMap ≫ p) (j.leftMap ≫ q)
      (by rw [post_comp, post_comp]; exact hp.1)
    obtain ⟨v,⟨vl,vr⟩,_⟩ := y.universal (i.rightMap ≫ p) (j.rightMap ≫ q)
      (by rw [post_comp, post_comp]; exact hp.2)
    obtain ⟨w,⟨wl,wr⟩,_⟩ := k.universal u v
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · apply i.ext
      · rw [← Category.assoc, UnionCone.desc_left, Category.assoc, wl, ul]
      · rw [← Category.assoc, UnionCone.desc_right, Category.assoc, wr, vl]
    · apply j.ext
      · rw [← Category.assoc, UnionCone.desc_left, Category.assoc, wl, ur]
      · rw [← Category.assoc, UnionCone.desc_right, Category.assoc, wr, vr]
    · rintro g ⟨gl,gr⟩
      apply k.ext
      · rw [wl]
        apply x.ext
        · rw [ul, ← gl, ← Category.assoc i.leftMap, UnionCone.desc_left, Category.assoc]
        · rw [ur, ← gr, ← Category.assoc j.leftMap, UnionCone.desc_left, Category.assoc]
      · rw [wr]
        apply y.ext
        · rw [vl, ← gl, ← Category.assoc i.rightMap, UnionCone.desc_right, Category.assoc]
        · rw [vr, ← gr, ← Category.assoc j.rightMap, UnionCone.desc_right, Category.assoc]

@[simp] theorem pair_ll : i.leftMap ≫ (x.pair y i j k).leftMap = x.leftMap ≫ k.leftMap :=
  i.desc_left _ _

@[simp] theorem pair_lr : i.rightMap ≫ (x.pair y i j k).leftMap = y.leftMap ≫ k.rightMap :=
  i.desc_right _ _

@[simp] theorem pair_rl : j.leftMap ≫ (x.pair y i j k).rightMap = x.rightMap ≫ k.leftMap :=
  j.desc_left _ _

@[simp] theorem pair_rr : j.rightMap ≫ (x.pair y i j k).rightMap = y.rightMap ≫ k.rightMap :=
  j.desc_right _ _

end BoundaryPushout

end Wormholes.Spatial.Germ.Outward
