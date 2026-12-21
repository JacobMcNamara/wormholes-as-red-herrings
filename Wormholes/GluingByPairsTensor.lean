module

public import Wormholes.GluingByPairs

/-!
# Gluing independently on the two summands

Disjoint union of the results agrees with gluing all pairs of
boundary components in the disjoint union.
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

namespace GluingDiagram

def swing (hermitianData : Boundary.HermitianData Component) (A B U : Boundary.{w} Component) :
    (BoundaryBeforeGluing hermitianData A U).sum B ⟶ BoundaryBeforeGluing hermitianData (A.sum B) U :=
  Boundary.swap _ B ≫ isolate hermitianData B A U ≫ paired (Boundary.swap B A) (𝟙 _)

variable (p : BoundaryTest hermitianData)

theorem pull_isolate (a : p.Maps A) (b : p.Maps B) (x : p.Maps (U.sum (hermitianData.dual U))) :
    pull p.componentFunctor (isolate hermitianData A B U) (join p.componentFunctor (join p.componentFunctor
      a b) x) =
      join p.componentFunctor a (join p.componentFunctor b x) :=
  p.pull_inv (p.pull_assoc a b x)

theorem pull_swing (a : p.Maps A) (b : p.Maps B) (x : p.Maps (U.sum (hermitianData.dual U))) :
    pull p.componentFunctor (swing hermitianData A B U) (join p.componentFunctor (join p.componentFunctor a
      b) x) =
      join p.componentFunctor (join p.componentFunctor a x) b := by
  rw [swing, pull_comp, pull_comp, pull_pair, pull_id, pull_swap, pull_isolate, pull_swap]

theorem tensor_merge (hermitianData : Boundary.HermitianData Component) (A B U V : Boundary.{w} Component) :
    swapMiddle A (U.sum (hermitianData.dual U)) B (V.sum (hermitianData.dual V)) ≫
      paired (𝟙 (A.sum B)) (shuffle hermitianData U U V V) =
    isolate hermitianData (BoundaryBeforeGluing hermitianData A U) B V ≫
      paired (swing hermitianData A B U) (𝟙 _) ≫ merge hermitianData (A.sum B) U V := by
  apply boundaryBeforeGluing_ext
  intro q x y
  induction x using q.cases_pair with
  | h a b =>
    induction y using q.cases_pair with
    | h u v =>
      rw [pull_comp, pull_pair, pull_id, q.pull_shuffle, pull_middle,
        pull_comp, pull_comp, pull_merge, pull_pair, pull_id, pull_swing, pull_isolate]

end GluingDiagram

namespace GluingByPairs

variable (gluing : GluingByPairs hermitianData unionData)

theorem disjoint_right (x : OutgoingIsoClass boundaryFunctor (BoundaryBeforeGluing hermitianData A U))
    (y : OutgoingIsoClass boundaryFunctor B) :
    gluing.gluePair (A.sum B) U (relabelBoundary (swing hermitianData A B U) (unionData.pair x y)) =
      unionData.pair (gluing.gluePair A U x) y := by
  rw [swing, ← relabelBoundary_comp, unionData.pair_swap gluing.symm, ← relabelBoundary_comp,
    gluing.natural_free, gluing.disjoint,
    unionData.pair_swap gluing.symm]

theorem glue_tensor (r : Decomposition hermitianData A B) (s : Decomposition hermitianData X Y)
    (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor X) :
    gluing.glue (r.tensor s) (unionData.pair x y) = unionData.pair (gluing.glue r x) (gluing.glue s y) := by
  unfold glue
  simp only [Decomposition.tensor, tensor_merge]
  erw [← relabelBoundary_comp, ← unionData.pair_relabelBoundary, ← relabelBoundary_comp, ← relabelBoundary_comp, gluing.iterate, gluing.natural_free,
    gluing.disjoint, gluing.disjoint_right]

end GluingByPairs

end Wormholes.Spatial.Germ.Outward
