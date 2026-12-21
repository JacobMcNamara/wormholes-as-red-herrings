module

public import Wormholes.GluingByPairsChange

/-!
# The two lists of labelled internal edges

For each edge, use the endpoint sent to the first copy of the new
list. This keeps the complete isomorphism even when the reversal acts
trivially on the set of objects.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

def component (f : A ⟶ B) {i : A.Index} {j : B.Index} (h : f.indexEquiv i = j) :
    A.piece i ≅ B.piece j :=
  f.onPiece i ≪≫ eqToIso (congrArg B.piece h)

theorem pull_component (p : BoundaryTest hermitianData) (f : A ⟶ B) (b : p.Maps B)
    {i : A.Index} {j : B.Index} (h : f.indexEquiv i = j) :
    pull p.componentFunctor f b i = p.componentFunctor.map (component f h).hom ≫ b j := by
  subst j
  simp [component, pull]

namespace Change

open scoped Classical
variable (d : Change hermitianData A U V)

def straight : Boundary.{w} Component :=
  ⟨{i // d.direct i}, fun i => U.piece i.val⟩

def flipped : Boundary.{w} Component :=
  ⟨{i // ¬d.direct i}, fun i => U.piece i.val⟩

def before : d.straight.sum d.flipped ⟶ U :=
  ⟨Equiv.sumCompl d.direct, fun
    | .inl _ => Iso.refl _
    | .inr _ => Iso.refl _⟩

def after : d.straight.sum (hermitianData.dual d.flipped) ⟶ V :=
  ⟨(Equiv.sumCompl d.direct).trans d.bijection, fun
    | .inl i => component d.map (d.direct_first i.val i.property)
    | .inr i => component d.map (d.reverse_second i.val i.property)⟩

variable (p : BoundaryTest hermitianData)

def onStraight (x : p.Maps U) : p.Maps d.straight := fun i => x i.val
def onFlipped (x : p.Maps U) : p.Maps d.flipped := fun i => x i.val

theorem pull_before (x : p.Maps U) :
    pull p.componentFunctor d.before x = join p.componentFunctor (d.onStraight p x) (d.onFlipped p x) := by
  funext j
  rcases j with i|i
  · exact (congrArg (· ≫ x i.val) (p.componentFunctor.map_id _)).trans (Category.id_comp _)
  · exact (congrArg (· ≫ x i.val) (p.componentFunctor.map_id _)).trans (Category.id_comp _)

theorem pull_after {a : p.Maps A} {x : p.Maps U} {y : p.Maps V}
    (h : pull p.componentFunctor d.map (join p.componentFunctor a (p.asOutgoing y y)) =
      join p.componentFunctor a (p.asOutgoing x x)) :
    pull p.componentFunctor d.after y =
      join p.componentFunctor (d.onStraight p x) (p.forgetArrowOfTime.incoming (d.onFlipped p x)) := by
  funext j
  rcases j with i|i
  · have he := pull_component p d.map (join p.componentFunctor a (p.asOutgoing y y))
      (d.direct_first i.val i.property)
    exact he.symm.trans (congrFun h _)
  · have he := pull_component p d.map (join p.componentFunctor a (p.asOutgoing y y))
      (d.reverse_second i.val i.property)
    exact he.symm.trans (congrFun h _)

end Change
end GluingDiagram

end Wormholes.Spatial.Germ.Outward
