module

public import Wormholes.GluingCompositionTrace
public import Wormholes.SpatialOutwardAssociator
public import Wormholes.SpatialOutwardUnit

/-!
# Gluing 𝓧-bordisms and taking their super-traces

The action on 𝓧-isomorphism classes performs each identification
of boundary components. It respects composition of diagrams and
disjoint union. In `SourceBoundaryGluing` we construct this action by
gluing germs of spacetime. The properties below then give
associativity and the trace identities independently of ζ.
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

local notation "emptyBoundary" => Boundary.empty Component

structure GluingAction (hermitianData : Boundary.HermitianData Component) (unionData :
    Union boundaryFunctor) where
  act : ∀ {A B}, GluingDiagram hermitianData A B → OutgoingIsoClass boundaryFunctor A →
    OutgoingIsoClass boundaryFunctor B
  reindex : ∀ {A B} (u : A ⟶ B) x, act (GluingDiagram.reindex hermitianData u) x = relabelBoundary u x
  seq : ∀ {A B X} (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ : GluingDiagram hermitianData B X) x,
    act (diagram₁.seq diagram₂) x = act diagram₂ (act diagram₁ x)
  tensor : ∀ {A B X Y} (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ :
    GluingDiagram hermitianData X Y) x y,
    act (diagram₁.tensor diagram₂) (unionData.pair x y) = unionData.pair (act diagram₁ x) (act diagram₂ y)
  symm : unionData.Symmetric
  assoc : unionData.Associative
  empty : OutgoingIsoClass boundaryFunctor (emptyBoundary)
  unit : ∀ {A} (x : OutgoingIsoClass boundaryFunctor A), relabelBoundary (Boundary.unitL A) x =
    unionData.pair empty x

namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)

def compose (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor
    hermitianData A B) : BordismIsoClass boundaryFunctor hermitianData A X :=
  gluing.act (GluingDiagram.composition hermitianData A B X) (unionData.pair f g)

def supertrace (f : BordismIsoClass boundaryFunctor hermitianData A A) : BordismIsoClass boundaryFunctor
    hermitianData (emptyBoundary) (emptyBoundary) :=
  gluing.act (GluingDiagram.supertrace hermitianData A) f

/-- A diagram and a proof that gluing x according to it gives y. -/
structure Gluing {A B : Boundary.{w} Component} (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) where
  diagram : GluingDiagram hermitianData A B
  value : gluing.act diagram x = y

def rename (u : A ⟶ B) (x : OutgoingIsoClass boundaryFunctor A) : gluing.Gluing x (relabelBoundary u x) :=
  ⟨_, gluing.reindex u x⟩

def keep (x : OutgoingIsoClass boundaryFunctor A) : gluing.Gluing x x :=
  ⟨_, (gluing.reindex (𝟙 A) x).trans (relabelBoundary_id x)⟩

def swap (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B) :
    gluing.Gluing (unionData.pair x y) (unionData.pair y x) :=
  ⟨_, (gluing.reindex _ _).trans (unionData.pair_swap gluing.symm x y)⟩

def associate (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B)
    (z : OutgoingIsoClass boundaryFunctor X) :
    gluing.Gluing (unionData.pair (unionData.pair x y) z) (unionData.pair x (unionData.pair y z)) :=
  ⟨_, (gluing.reindex _ _).trans (unionData.pair_assoc gluing.assoc x y z)⟩

def unassociate (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B)
    (z : OutgoingIsoClass boundaryFunctor X) :
    gluing.Gluing (unionData.pair x (unionData.pair y z)) (unionData.pair (unionData.pair x y) z) where
  diagram := GluingDiagram.reindex hermitianData (inv (show _ ⟶ _ from Boundary.assoc A B X))
  value := by
    rw [gluing.reindex, ← unionData.pair_assoc gluing.assoc x y z, relabelBoundary_comp, IsIso.hom_inv_id,
      relabelBoundary_id]

def attach (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor
    hermitianData A B) : gluing.Gluing (unionData.pair f g) (gluing.compose g f) :=
  ⟨GluingDiagram.composition hermitianData A B X,rfl⟩

def supertraceGluing (x : BordismIsoClass boundaryFunctor hermitianData A A) : gluing.Gluing x
    (gluing.supertrace x) :=
  ⟨GluingDiagram.supertrace hermitianData A,rfl⟩

def product (f : BordismIsoClass boundaryFunctor hermitianData A B) (g : BordismIsoClass boundaryFunctor
    hermitianData X Y) :
    gluing.Gluing (unionData.pair f g) (unionData.tensor hermitianData f g) :=
  gluing.rename (shuffle hermitianData A B X Y) _

namespace Gluing

variable {gluing} {x : OutgoingIsoClass boundaryFunctor A} {y : OutgoingIsoClass boundaryFunctor B}
  {z : OutgoingIsoClass boundaryFunctor X} {w' : OutgoingIsoClass boundaryFunctor Y}

def followedBy (r : gluing.Gluing x y) (s : gluing.Gluing y z) : gluing.Gluing x z where
  diagram := r.diagram.seq s.diagram
  value := by rw [gluing.seq, r.value, s.value]

def pair (r : gluing.Gluing x y) (s : gluing.Gluing z w') : gluing.Gluing (unionData.pair x z)
    (unionData.pair y w') where
  diagram := r.diagram.tensor s.diagram
  value := by rw [gluing.tensor, r.value, s.value]

theorem eq (r : gluing.Gluing x y) {y' : OutgoingIsoClass boundaryFunctor B} (s : gluing.Gluing x y')
    (h : ∀ (p : BoundaryTest hermitianData) (a : p.Maps A), ∃ (b : p.Maps B) (P : Prop),
      r.diagram.Sends p a b P ∧ s.diagram.Sends p a b P) : y = y' :=
  r.value.symm.trans ((congrArg (fun k => gluing.act k x)
    (GluingDiagram.ext_sends r.diagram s.diagram h)).trans s.value)

end Gluing
end GluingAction

end Wormholes.Spatial.Germ.Outward
