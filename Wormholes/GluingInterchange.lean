module

public import Wormholes.GluingComposition

/-!
# Interchange for disjoint union and gluing

Gluing separately at two boundaries and taking the disjoint union
gives the same conditions on maps as gluing along their disjoint
union. This argument requires no identity bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {unionData : Union boundaryFunctor}


namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)

open GluingDiagram

def middle (a : OutgoingIsoClass boundaryFunctor A) (b : OutgoingIsoClass boundaryFunctor B)
    (x : OutgoingIsoClass boundaryFunctor X) (y : OutgoingIsoClass boundaryFunctor Y) :
    gluing.Gluing (unionData.pair (unionData.pair a b) (unionData.pair x y))
      (unionData.pair (unionData.pair a x) (unionData.pair b y)) :=
  (gluing.associate a b (unionData.pair x y)).followedBy
    (((gluing.keep a).pair ((gluing.unassociate b x y).followedBy
      (((gluing.swap b x).pair (gluing.keep y)).followedBy (gluing.associate x b y)))).followedBy
      (gluing.unassociate a x (unionData.pair b y)))

theorem sends_middle (u : OutgoingIsoClass boundaryFunctor A) (v : OutgoingIsoClass boundaryFunctor B)
    (r : OutgoingIsoClass boundaryFunctor X) (s : OutgoingIsoClass boundaryFunctor Y)
    (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) (y : p.Maps Y) :
    (gluing.middle u v r s).diagram.Sends p (join p.componentFunctor (join p.componentFunctor a b)
      (join p.componentFunctor x y))
      (join p.componentFunctor (join p.componentFunctor a x) (join p.componentFunctor b y)) True :=
  ((sends_assoc a b (join p.componentFunctor x y)).comp
    (((sends_id p a).tensor ((sends_unassoc b x y).comp
      (((sends_swap b x).tensor (sends_id p y)).comp (sends_assoc x b y)))).comp
      (sends_unassoc a x (join p.componentFunctor b y)))).iff (by simp)

theorem interchange (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (j : BordismIsoClass boundaryFunctor hermitianData V Y) (i : BordismIsoClass boundaryFunctor hermitianData
      U V) :
    unionData.tensor hermitianData (gluing.compose g f) (gluing.compose j i) = gluing.compose
      (unionData.tensor hermitianData g j) (unionData.tensor hermitianData f i) := by
  let l := ((gluing.attach g f).pair (gluing.attach j i)).followedBy (gluing.product _ _)
  let r := (gluing.middle f g i j).followedBy (((gluing.product f i).pair (gluing.product g j)).followedBy
    (gluing.attach _ _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₁ z₂ =>
  induction z₁ using p.cases_pair with | h v₀ v₁ =>
  induction z₂ using p.cases_pair with | h v₂ v₃ =>
  induction v₀ using p.cases_asOutgoing with | h a b =>
  induction v₁ using p.cases_asOutgoing with | h c d =>
  induction v₂ using p.cases_asOutgoing with | h e k =>
  induction v₃ using p.cases_asOutgoing with | h u v =>
  exact agree
    (((sends_composition p a b c d).tensor (sends_composition p e k u v)).comp (sends_product p _ _ _ _))
    ((gluing.sends_middle f g i j p _ _ _ _).comp
      (((sends_product p a b e k).tensor (sends_product p c d u v)).comp
        (sends_composition p _ _ _ _))) (by simp [join_eq])

end GluingAction

end Wormholes.Spatial.Germ.Outward
