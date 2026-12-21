module

public import Wormholes.SourceSpliced
public import Wormholes.GluingElementsComposition

/-!
# Composition of 𝓧-bordisms by gluing (§3.1)

For N : B ⟶ D followed by N' : D ⟶ R, use (3.10) to present them
with all boundaries outgoing. Their disjoint union has two copies
of D with opposite arrows of time. Glue along those two copies and
retain the incoming identification at B and the outgoing one at R.

`compose_eq` and `compose_rep` relate the resulting operation on classes
to the gluing of representatives. The order of the arguments in
`compose g f` is g ∘ f.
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
local notation "regions" => outgoingRegions sliceFunctor

open GluingDiagram

/-- The 𝓧-isomorphism class of a bordism B ⟶ D relative to
its boundary identifications, using the presentation ∅ ⟶ D ⊔ B^∨. -/
abbrev XBordism (sliceFunctor : Component ⥤ Slice sources boundaryModel) (hermitianData :
    Boundary.HermitianData Component) (B D : Boundary.{w} Component) :=
  BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData B D

/-- The boundary maps a and b into the same germ along X
represent the bordism f. -/
abbrev RepresentsBordism (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (f : XBordism sliceFunctor hermitianData B D) (a : BoundaryMaps sliceFunctor B X)
    (b : BoundaryMaps sliceFunctor D X) : Prop := (regions).realization.Represents forgetArrow f (M :=
      germOf X) a b

/-- Keep b and reverse the arrow of time for a, as in (3.10). -/
abbrev allOutgoing (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    BoundaryMaps sliceFunctor (D.sum (hermitianData.dual B)) X := combine b (incomingAsOutgoing forgetArrow a)

theorem allOutgoing_along (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) (l : germOf X ⟶ germOf T) :
    along (allOutgoing forgetArrow a b) l = allOutgoing forgetArrow (along a l) (along b l) := by
  rw [allOutgoing,combine_along]
  have e : along (incomingAsOutgoing forgetArrow a) l = incomingAsOutgoing forgetArrow (along a l) := by
    funext i
    exact Category.assoc _ _ _
  rw [e]

theorem mapsBeforeGluing_exchange (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X)
    (d : BoundaryMaps sliceFunctor R X) :
    reindexEdges (exchangeOutputs D (hermitianData.dual B) R (hermitianData.dual D))
      (mapsBeforeGluing forgetArrow (allOutgoing forgetArrow a d) b c) = combine (allOutgoing forgetArrow a b)
        (allOutgoing forgetArrow c d) := by
  unfold reindexEdges exchangeOutputs mapsBeforeGluing allOutgoing combine
  erw [pull_comp,pull_comp _ (Boundary.paired (Boundary.swap D R) (𝟙 _)) _ _,
    pull_middle,pull_pair,pull_id,pull_swap,pull_middle]

variable [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
  {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X} {c : BoundaryMaps sliceFunctor D Y}
    {d : BoundaryMaps sliceFunctor R Y}
  {l : (germs sources).obj X ⟶ (germs sources).obj T} {r : (germs sources).obj Y ⟶ (germs sources).obj T}
  {f : XBordism sliceFunctor hermitianData B D} {g : XBordism sliceFunctor hermitianData D R}
    {z : XBordism sliceFunctor hermitianData B R}

theorem compose_gluePair (g : XBordism sliceFunctor hermitianData D R)
    (f : XBordism sliceFunctor hermitianData B D) :
    (gluingAction o).compose g f = Bordism.gluePair o (R.sum (hermitianData.dual B)) D
      (relabelBoundary (exchangeOutputs D (hermitianData.dual B) R (hermitianData.dual D))
        ((Bordism.union sliceFunctor).pair f g)) := by
  rw [GluingAction.compose,composition_eq_gluePair,GluingAction.seq,GluingAction.reindex]
  exact (pairGluing o).act_gluePair _

theorem compose_eq (hf : RepresentsBordism forgetArrow f a b) (hg : RepresentsBordism forgetArrow g c d)
    (h : GluedAlongBoundary b c l r)
    (hz : RepresentsBordism forgetArrow z (along a l) (along d r)) : (gluingAction o).compose g f = z := by
  rw [compose_gluePair]
  have hx := (boundaryIdentifications_of_represents o hf).compact
  have hy := (boundaryIdentifications_of_represents o hg).compact
  have p : Displays f (allOutgoing forgetArrow a b) := hf
  have q : Displays g (allOutgoing forgetArrow c d) := hg
  have k := p.pair q hx hy
  rw [allOutgoing_along,allOutgoing_along] at k
  apply gluePair_eq o (k.relabelBoundary _ _ (mapsBeforeGluing_exchange forgetArrow _ _ _ _))
    (h.gluesBoundaryPairs hx hy)
  erw [allOutgoing_along,along_comp,along_comp,UnionCone.desc_left,UnionCone.desc_right]
  exact hz

theorem compose_rep (hf : RepresentsBordism forgetArrow f a b) (hg : RepresentsBordism forgetArrow g c d)
    (h : GluedAlongBoundary b c l r)
    (ht : IsCompact T.carrier) : RepresentsBordism forgetArrow ((gluingAction o).compose g f) (along a l)
      (along d r) := by
  have hx := boundaryIdentifications_of_represents o hf
  have hy := boundaryIdentifications_of_represents o hg
  let q := family (boundaryComponents sliceFunctor D)
  obtain ⟨z,hz⟩ := exists_bordism o (hx.exterior q hy ht
    (h.gluedRegions q hx.compact hy.compact hx.outgoingEmbedded))
  rw [compose_eq o hf hg h (z := z) hz]
  exact hz

end Wormholes.Source.SmoothStack.GermRep.Bordism
