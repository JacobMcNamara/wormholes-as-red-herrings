module

public import Wormholes.GluingByPairsRelations

/-!
# Equivalence of the local and functorial formulations

Fix the groupoid of boundaries, a set-valued functor on it and a
disjoint union operation. Giving an action of all gluing diagrams is
equivalent to giving gluing along pairs D, D^∨ satisfying five equations.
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

namespace GluingAction

variable (gluing₁ : GluingAction hermitianData unionData)

def toGluingByPairs : GluingByPairs hermitianData unionData where
  symm := gluing₁.symm
  assoc := gluing₁.assoc
  empty := gluing₁.empty
  unit := gluing₁.unit
  gluePair A U := gluing₁.act (GluingDiagram.gluePair hermitianData A U)
  zero x := by
    rw [← gluing₁.reindex, ← gluing₁.seq, pad_gluePair, gluing₁.reindex, relabelBoundary_id]
  natural f g x := by
    rw [← gluing₁.reindex, ← gluing₁.seq, blocks_gluePair, gluing₁.seq, gluing₁.reindex]
  reverse A U x := by
    rw [← gluing₁.reindex, ← gluing₁.seq, reverse_gluePair]
  iterate A U V x := by
    rw [← gluing₁.reindex, ← gluing₁.seq, merge_gluePair, gluing₁.seq]
  disjoint x y := by
    rw [← gluing₁.reindex, ← gluing₁.seq, isolate_gluePair, gluing₁.tensor, gluing₁.reindex, relabelBoundary_id]

/-- The action on a gluing diagram is determined by the action on paired components and changes of boundary identification. -/
theorem act_decomposition (r : Decomposition hermitianData A B) (x : OutgoingIsoClass boundaryFunctor A) :
    gluing₁.act r.diagram x = gluing₁.toGluingByPairs.glue r x := by
  rw [← split_gluePair, gluing₁.seq, gluing₁.reindex]
  rfl

theorem act_evaluate (diagram : GluingDiagram hermitianData A B) (x : OutgoingIsoClass boundaryFunctor A) :
    gluing₁.toGluingByPairs.toAction.act diagram x = gluing₁.act diagram x := by
  obtain ⟨s,hs⟩ := diagram.exists_decomposition
  have he : s.diagram = diagram := by
    ext p a b
    rw [Decomposition.diagram_rel,hs]
  change gluing₁.toGluingByPairs.evaluate diagram x = _
  rw [gluing₁.toGluingByPairs.evaluate_decomposition diagram s hs, ← gluing₁.act_decomposition, he]

theorem ext {gluing₁ gluing₂ : GluingAction hermitianData unionData} (h : ∀ {A B} (diagram :
    GluingDiagram hermitianData A B) x, gluing₁.act diagram x = gluing₂.act diagram x)
    (u : gluing₁.empty = gluing₂.empty) : gluing₁ = gluing₂ := by
  have ha : @gluing₁.act = @gluing₂.act := by funext A B diagram x; exact h diagram x
  cases gluing₁
  cases gluing₂
  congr

theorem toGluingByPairs_toAction : gluing₁.toGluingByPairs.toAction = gluing₁ :=
  ext (fun r x => gluing₁.act_evaluate r x) rfl

end GluingAction

namespace GluingByPairs

variable (gluing₁ : GluingByPairs hermitianData unionData)

theorem ext {gluing₁ gluing₂ : GluingByPairs hermitianData unionData}
    (h : ∀ A U x, gluing₁.gluePair A U x = gluing₂.gluePair A U x)
    (u : gluing₁.empty = gluing₂.empty) : gluing₁ = gluing₂ := by
  have ha : gluing₁.gluePair = gluing₂.gluePair := by funext A U x; exact h A U x
  cases gluing₁
  cases gluing₂
  congr

theorem toAction_toGluingByPairs : gluing₁.toAction.toGluingByPairs = gluing₁ :=
  ext (fun _ _ x => gluing₁.act_gluePair x) rfl

/-- The five identities for gluing pairs of boundary components are equivalent to an action of the gluing diagrams. -/
def actionEquiv (hermitianData : Boundary.HermitianData Component) (unionData : Union boundaryFunctor) :
    GluingByPairs hermitianData unionData ≃ GluingAction hermitianData unionData where
  toFun := toAction
  invFun := GluingAction.toGluingByPairs
  left_inv := toAction_toGluingByPairs
  right_inv := GluingAction.toGluingByPairs_toAction

end GluingByPairs

end Wormholes.Spatial.Germ.Outward
