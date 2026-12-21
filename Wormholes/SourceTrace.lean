module

public import Wormholes.SourceComposition

/-!
# The super-trace (3.27) by gluing the two ends of N : B ⟶ B

Use the given identifications of B with the incoming and outgoing
germs. The resulting closed manifold represents the super-trace.
For the ordinary trace (3.28) first change the outgoing identification
by θ_B. See SourceThermalOverlap for the cylinder case.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

open GluingDiagram

local notation "emptyBoundary" => Boundary.empty Component

abbrev blank (sliceFunctor : Component ⥤ Slice sources boundaryModel) (X : sources.GermRep) :
    BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X :=
  ComponentMaps.nil (sliceFunctor ⋙ Slice.forget sources boundaryModel) (germOf X)

theorem blank_eq (a : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X) : a = blank sliceFunctor X :=
  funext fun i => PEmpty.elim i

variable [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
  {b c : BoundaryMaps sliceFunctor B X} {f : XBordism sliceFunctor hermitianData B B}

theorem close_gluePair (f : XBordism sliceFunctor hermitianData B B) :
    (gluingAction o).supertrace f = prepare hermitianData (emptyBoundary)
      (Bordism.gluePair o (emptyBoundary) B (relabelBoundary (Boundary.unitL _) f)) := by
  rw [GluingAction.supertrace,supertrace,GluingAction.seq,GluingAction.reindex]
  exact congrArg (prepare hermitianData (emptyBoundary))
    ((pairGluing o).evaluate_decomposition (GluingDiagram.identifyPair hermitianData B)
      (Decomposition.identifyPair hermitianData B) (Decomposition.rel_identifyPair _ _) f)

omit [LocallyCompactSpace ModelSpace] in
theorem mapsBeforeGluing_close (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (hf : RepresentsBordism forgetArrow f c b) :
    Displays (relabelBoundary (Boundary.unitL _) f) (mapsBeforeGluing forgetArrow (blank sliceFunctor X) b c) :=
  Realization.RepresentsOutgoing.relabelBoundary hf _ _ (pull_unitL (componentGerm) _ _)

theorem close_eq {m : germOf X ⟶ germOf T} (hf : RepresentsBordism forgetArrow f c b)
    (h : GluesBoundaryPairs b c m)
    {z : XBordism sliceFunctor hermitianData (emptyBoundary) (emptyBoundary)}
      (hz : RepresentsBordism forgetArrow z (blank sliceFunctor T) (blank sliceFunctor T)) :
    (gluingAction o).supertrace f = z := by
  rw [close_gluePair]
  apply (prepare hermitianData (emptyBoundary)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply gluePair_eq o (mapsBeforeGluing_close forgetArrow hf) h
  have e : Displays (prepare hermitianData (emptyBoundary) ((prepare hermitianData (emptyBoundary)).symm z))
      (allOutgoing forgetArrow (blank sliceFunctor T) (blank sliceFunctor T)) := by
    rw [Equiv.apply_symm_apply]
    exact hz
  unfold prepare at e
  have k := e.pull
  rw [blank_eq (reindexEdges _ _)] at k
  rw [blank_eq (along _ _)]
  exact k

theorem close_rep (hf : RepresentsBordism forgetArrow f c b) :
    ∃ (T : sources.GermRep) (m : germOf X ⟶ germOf T), GluesBoundaryPairs b c m ∧
      RepresentsBordism forgetArrow ((gluingAction o).supertrace f) (blank sliceFunctor T)
        (blank sliceFunctor T) := by
  obtain ⟨T,m,h,k⟩ := gluePair_rep o (mapsBeforeGluing_close forgetArrow hf)
  refine ⟨T,m,h,?_⟩
  rw [close_gluePair]
  apply k.relabelBoundary
  funext i
  exact PEmpty.elim i

theorem close_presentation (hf : RepresentsBordism forgetArrow f c b) (n : sources.ClosedXManifold)
    (m : germOf X ⟶ (fullGerm sources).obj (sources.underlying n))
    (h : GluesBoundaryPairs (T := (wholeManifold sources).obj (sources.underlying n)) b c m) :
    identify o ((gluingAction o).supertrace f) = sources.classOf n.1 n.2 := by
  rw [close_eq o hf h (z := ofPresentation o n) (ofPresentation_boundary o n), identify_presentation]

end Wormholes.Source.SmoothStack.GermRep.Bordism
