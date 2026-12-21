module

public import Wormholes.GluingAction
public import Wormholes.GluingByPairsTensor

/-!
# The action of a gluing diagram

Use a decomposition to write the diagram as a change of boundary
identification followed by a single gluing along pairs. Independence
of the decomposition follows by factoring a change of decomposition.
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

/-- The diagram identifying U and U^∨ and preserving A. -/
def gluePair (hermitianData : Boundary.HermitianData Component) (A U : Boundary.{w} Component) :
    GluingDiagram hermitianData (BoundaryBeforeGluing hermitianData A U) A :=
  (Decomposition.mk U (𝟙 (BoundaryBeforeGluing hermitianData A U)) : Decomposition hermitianData _ _).diagram

end GluingDiagram

namespace GluingByPairs

variable (gluing : GluingByPairs hermitianData unionData)

def evaluate (diagram : GluingDiagram hermitianData A B) (x : OutgoingIsoClass boundaryFunctor A) :
    OutgoingIsoClass boundaryFunctor B :=
  gluing.glue (Classical.choose diagram.exists_decomposition) x

theorem evaluate_decomposition (diagram : GluingDiagram hermitianData A B) (s : Decomposition hermitianData A B)
    (hs : s.rel = diagram.rel) (x : OutgoingIsoClass boundaryFunctor A) :
    gluing.evaluate diagram x = gluing.glue s x :=
  gluing.glue_eq ((Classical.choose_spec diagram.exists_decomposition).trans hs.symm) x

theorem evaluate_diagram (r : Decomposition hermitianData A B) (x : OutgoingIsoClass boundaryFunctor A) :
    gluing.evaluate r.diagram x = gluing.glue r x :=
  gluing.evaluate_decomposition _ _ r.diagram_rel.symm x

/-- The functorial action requires no further gluing identities. -/
def toAction : GluingAction hermitianData unionData where
  act := gluing.evaluate
  reindex u x :=
    (gluing.evaluate_decomposition _ (Decomposition.reindex hermitianData u)
      (Decomposition.rel_reindex hermitianData u) x).trans (gluing.glue_reindex u x)
  seq r s x := by
    obtain ⟨a,ha⟩ := r.exists_decomposition
    obtain ⟨b,hb⟩ := s.exists_decomposition
    have he : (a.seq b).rel = (r.seq s).rel := by rw [Decomposition.rel_seq,ha,hb]; rfl
    rw [gluing.evaluate_decomposition _ _ he, gluing.glue_seq, gluing.evaluate_decomposition _ _ ha,
      gluing.evaluate_decomposition _ _ hb]
  tensor r s x y := by
    obtain ⟨a,ha⟩ := r.exists_decomposition
    obtain ⟨b,hb⟩ := s.exists_decomposition
    have he : (a.tensor b).rel = (r.tensor s).rel := by rw [Decomposition.rel_tensor,ha,hb]; rfl
    rw [gluing.evaluate_decomposition _ _ he, gluing.glue_tensor, gluing.evaluate_decomposition _ _ ha,
      gluing.evaluate_decomposition _ _ hb]
  symm := gluing.symm
  assoc := gluing.assoc
  empty := gluing.empty
  unit := gluing.unit

theorem act_gluePair (x : OutgoingIsoClass boundaryFunctor (BoundaryBeforeGluing hermitianData A U)) :
    gluing.toAction.act (GluingDiagram.gluePair hermitianData A U) x = gluing.gluePair A U x := by
  change gluing.evaluate (Decomposition.mk U (𝟙 _) : Decomposition hermitianData (BoundaryBeforeGluing
    hermitianData A U) A).diagram x = _
  rw [gluing.evaluate_diagram]
  change gluing.gluePair A U (relabelBoundary (𝟙 _) x) = _
  rw [relabelBoundary_id]

end GluingByPairs

end Wormholes.Spatial.Germ.Outward
