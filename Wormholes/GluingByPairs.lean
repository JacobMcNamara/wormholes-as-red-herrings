module

public import Wormholes.GluingByPairsFactor
public import Wormholes.SpatialOutwardAssociator
public import Wormholes.SpatialOutwardUnit

/-!
# Gluing two copies of a spatial manifold (§3.1)

Write all components of the boundary as outgoing, as in (3.10).
Identify the two copies of U in A ⊔ (U ⊔ U^∨) and keep A as the
boundary of the result. At this stage we specify the identities
for gluing. They cover U = ∅, changes of boundary identification,
exchanging the two copies, successive gluings and disjoint union.
For 𝓧-bordisms these identities are proved in SourceBoundaryGluing.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component} {unionData : Union boundaryFunctor}

open GluingDiagram
local notation "emptyBoundary" => Boundary.empty Component

namespace GluingDiagram

def pad (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) : A ⟶
    BoundaryBeforeGluing hermitianData A emptyBoundary :=
  Boundary.unitR A ≫ paired (𝟙 A) (Boundary.appendEmpty (dual_empty hermitianData) emptyBoundary)

def isolate (hermitianData : Boundary.HermitianData Component) (A B U : Boundary.{w} Component) :
    A.sum (BoundaryBeforeGluing hermitianData B U) ⟶ BoundaryBeforeGluing hermitianData (A.sum B) U :=
  inv (show _ ⟶ _ from Boundary.assoc A B (U.sum (hermitianData.dual U)))

end GluingDiagram

/-- A symmetric disjoint union and a single local gluing operation. -/
structure GluingByPairs (hermitianData : Boundary.HermitianData Component) (unionData :
    Union boundaryFunctor) where
  symm : unionData.Symmetric
  assoc : unionData.Associative
  empty : OutgoingIsoClass boundaryFunctor (emptyBoundary)
  unit : ∀ {A} (x : OutgoingIsoClass boundaryFunctor A), relabelBoundary (Boundary.unitL A) x =
    unionData.pair empty x
  gluePair : ∀ (A U : Boundary.{w} Component), OutgoingIsoClass boundaryFunctor (BoundaryBeforeGluing
    hermitianData A U) → OutgoingIsoClass boundaryFunctor A
  zero : ∀ {A} (x : OutgoingIsoClass boundaryFunctor A), gluePair A (emptyBoundary)
    (relabelBoundary (pad hermitianData A) x) = x
  natural : ∀ {A B U V} (f : A ⟶ B) (g : U ⟶ V) x,
    gluePair B V (relabelBoundary (blocks hermitianData f g) x) = relabelBoundary f (gluePair A U x)
  reverse : ∀ A U x, gluePair A (hermitianData.dual U) (relabelBoundary (flipBlock hermitianData A U) x) =
    gluePair A U x
  iterate : ∀ A U V x, gluePair A (U.sum V) (relabelBoundary (merge hermitianData A U V) x) =
    gluePair A U (gluePair (BoundaryBeforeGluing hermitianData A U) V x)
  disjoint : ∀ {A B U} (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor
    (BoundaryBeforeGluing hermitianData B U)),
    gluePair (A.sum B) U (relabelBoundary (isolate hermitianData A B U) (unionData.pair x y)) =
      unionData.pair x (gluePair B U y)

namespace GluingByPairs

variable (gluing : GluingByPairs hermitianData unionData)

/-- The result is independent of the order of the pairs and of the choice of which copy to regard as incoming. -/
theorem change (d : Change hermitianData A U V) (x : OutgoingIsoClass boundaryFunctor (BoundaryBeforeGluing
    hermitianData A U)) :
    gluing.gluePair A V (relabelBoundary d.map x) = gluing.gluePair A U x := by
  obtain ⟨z,rfl⟩ := (relabelBoundary (R := boundaryFunctor) d.original).surjective x
  rw [relabelBoundary_comp, d.factor, Change.revised,
    Change.original, ← relabelBoundary_comp, ← relabelBoundary_comp,
    gluing.natural, relabelBoundary_id, gluing.iterate, gluing.reverse, ← relabelBoundary_comp, gluing.natural,
      relabelBoundary_id, gluing.iterate]

/-- Change the boundary identification according to the decomposition, then glue the paired components. -/
def glue (r : Decomposition hermitianData A B) (x : OutgoingIsoClass boundaryFunctor A) :
    OutgoingIsoClass boundaryFunctor B :=
  gluing.gluePair B r.inside (relabelBoundary r.split x)

theorem glue_eq {r s : Decomposition hermitianData A B} (h : r.rel = s.rel)
    (x : OutgoingIsoClass boundaryFunctor A) :
    gluing.glue r x = gluing.glue s x := by
  have hd := gluing.change (r.changeOfEq s h) (relabelBoundary r.split x)
  change gluing.gluePair B s.inside (relabelBoundary (r.change s) (relabelBoundary r.split x)) = _ at hd
  rw [relabelBoundary_comp, r.split_change] at hd
  exact hd.symm

theorem glue_reindex (f : A ⟶ B) (x : OutgoingIsoClass boundaryFunctor A) :
    gluing.glue (Decomposition.reindex hermitianData f) x = relabelBoundary f x := by
  change gluing.gluePair B emptyBoundary (relabelBoundary (f ≫ pad hermitianData B) x) = _
  rw [← relabelBoundary_comp, gluing.zero]

theorem natural_free (f : A ⟶ B) (x : OutgoingIsoClass boundaryFunctor (BoundaryBeforeGluing hermitianData
    A U)) :
    gluing.gluePair B U (relabelBoundary (paired f (𝟙 _)) x) = relabelBoundary f (gluing.gluePair A U x) := by
  have hh := gluing.natural f (𝟙 U) x
  rw [blocks, dual_id] at hh
  unfold paired at hh
  rw [Boundary.pair_id] at hh
  exact hh

theorem glue_seq (r : Decomposition hermitianData A B) (s : Decomposition hermitianData B X)
    (x : OutgoingIsoClass boundaryFunctor A) :
    gluing.glue (r.seq s) x = gluing.glue s (gluing.glue r x) := by
  change gluing.gluePair X (s.inside.sum r.inside)
    (relabelBoundary (r.split ≫ paired s.split (𝟙 _) ≫ merge hermitianData X s.inside r.inside) x) = _
  rw [← relabelBoundary_comp, ← relabelBoundary_comp, gluing.iterate, gluing.natural_free]
  rfl

end GluingByPairs

end Wormholes.Spatial.Germ.Outward
