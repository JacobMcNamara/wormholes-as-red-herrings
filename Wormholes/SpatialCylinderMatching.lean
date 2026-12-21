module

public import Wormholes.SpatialKetBoundaryMaps
public import Wormholes.SpatialGluingDisjointUnions
public import Wormholes.SpatialTripleReversal

/-!
# The three matching equations for the three bordisms in the cylinder contraction

The two middle legs carry the same twist and the same change by the
Hermitian structure. Pullback by the twist and the mirror are injective.
Cancelling them recovers the matching equation on the original labels.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
    {A : Boundary.{w} Component}
  {M N Q S : E} (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso

def chainOut (a : ComponentMaps componentFunctor A M) (d e : ComponentMaps componentFunctor A Q)
    (x : UnionCone Q M) :
    ComponentMaps componentFunctor ((A.sum (conjugateBoundary A)).sum A) x.apex :=
  join componentFunctor (join componentFunctor (post componentFunctor a x.rightMap)
    (post componentFunctor (pull componentFunctor (θ (conjugateBoundary A))
      (forgetArrow.pullRhoInv A Q d)) x.leftMap)) (post componentFunctor e x.leftMap)

def chainIn (b c : ComponentMaps componentFunctor A N) (f : ComponentMaps componentFunctor A S)
    (y : UnionCone N S) :
    ComponentMaps componentFunctor ((A.sum (conjugateBoundary A)).sum A) y.apex :=
  join componentFunctor (join componentFunctor (post componentFunctor b y.leftMap)
    (post componentFunctor (pull componentFunctor (θ (conjugateBoundary A))
      (forgetArrow.pullRhoInv A N c)) y.leftMap)) (post componentFunctor f y.rightMap)

variable {a : ComponentMaps componentFunctor A M} {b c : ComponentMaps componentFunctor A N}
  {d e : ComponentMaps componentFunctor A Q} {f : ComponentMaps componentFunctor A S}

theorem matching_iff (x : UnionCone Q M) (y : UnionCone N S) {T : E}
    (p : x.apex ⟶ T) (q : y.apex ⟶ T) :
    post componentFunctor (forgetArrow.chainOut a d e x) p = post componentFunctor (forgetArrow.chainIn b c
      f y) q ↔
      post componentFunctor a (x.rightMap ≫ p) = post componentFunctor b (y.leftMap ≫ q) ∧
      post componentFunctor c (y.leftMap ≫ q) = post componentFunctor d (x.leftMap ≫ p) ∧
      post componentFunctor e (x.leftMap ≫ p) = post componentFunctor f (y.rightMap ≫ q) := by
  simp only [chainOut, chainIn, post_join, ← post_comp, join_eq, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [post_pull, post_pull, forgetArrow.post_pullRhoInv, forgetArrow.post_pullRhoInv,
    (pull_injective componentFunctor (T := T) (θ (conjugateBoundary A))).eq_iff,
      (forgetArrow.pullRhoInv A T).injective.eq_iff, eq_comm]

def matching (x : UnionCone Q M) (y : UnionCone N S)
    (z : BoundaryPushout (forgetArrow.chainOut a d e x) (forgetArrow.chainIn b c f y)) :
    ChainCone a b c d e f :=
  ChainCone.parallel x y z (fun p q => forgetArrow.matching_iff x y p q)

end Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime
