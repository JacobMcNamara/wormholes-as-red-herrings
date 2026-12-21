module

public import Wormholes.SourceSelfGluingBoundary
public import Wormholes.SourceGermBoundaryMapsIso

/-!
# Self-gluing of a compact region

For a region with outgoing boundary B ⊔ (D ⊔ D^∨), identify
the two copies of D. The resulting 𝓧-isomorphism class relative
to B is independent of the representative and of the choice
of glued region. The proof compares two gluings relative to B.
It does not require uniqueness of a path of 𝓧-structures on
the whole region.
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

local notation "regions" => outgoingRegions sliceFunctor

open GluingDiagram

abbrev Displays (x : OutgoingIsoClass (regions).restriction B) (a : BoundaryMaps sliceFunctor B X) : Prop :=
  (regions).realization.RepresentsOutgoing x (M := germOf X) a

theorem along_comp (a : BoundaryMaps sliceFunctor B X) (m : germOf X ⟶ germOf Y) (n : germOf Y ⟶ germOf T) :
    along (along a m) n = along a (m ≫ n) := by
  funext i
  exact Category.assoc (a i) m n

theorem along_id (a : BoundaryMaps sliceFunctor B X) : along a (𝟙 _) = a := by
  funext i
  exact Category.comp_id (a i)

variable [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
include o

theorem exists_gluePair (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing hermitianData B D)) :
    ∃ (y : OutgoingIsoClass (regions).restriction B) (X T : sources.GermRep) (a : BoundaryMaps sliceFunctor B X)
      (b c : BoundaryMaps sliceFunctor D X) (m : germOf X ⟶ germOf T),
      Displays x (mapsBeforeGluing forgetArrow a b c) ∧ GluesBoundaryPairs b c m ∧ Displays y (along a m) := by
  obtain ⟨X,e,hx,h⟩ := has_outgoing x
  obtain ⟨a,b,c,rfl⟩ := mapsBeforeGluing_cases forgetArrow e
  have hk := mapsBeforeGluing_boundaryIdentifications o h
  obtain ⟨T,m,hm,ht⟩ := exists_gluingOfPairs hk
  obtain ⟨y,hy⟩ := (hm.outgoing hk ht).represents
  exact ⟨y,X,T,a,b,c,m,hx,hm,hy⟩

/-- Glue the two copies of D and retain the identifications at B. -/
def gluePair (B D : Boundary.{w} Component) (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing
    hermitianData B D)) :
    OutgoingIsoClass (regions).restriction B :=
  (exists_gluePair o x).choose

variable {x : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction (BoundaryBeforeGluing hermitianData
  B D)}
  {y : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B} {a : BoundaryMaps sliceFunctor B X}
    {b c : BoundaryMaps sliceFunctor D X}

theorem gluePair_rep (h : Displays x (mapsBeforeGluing forgetArrow a b c)) :
    ∃ (T : sources.GermRep) (m : germOf X ⟶ germOf T), GluesBoundaryPairs b c m ∧ Displays (gluePair o B D x)
      (along a m) := by
  obtain ⟨W,T,u,v,w,m,hx,hm,hy⟩ := (exists_gluePair o x).choose_spec
  obtain ⟨e,he⟩ := hx.compare h
  erw [mapsBeforeGluing_post,mapsBeforeGluing_eq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨T,e.inv ≫ m,hm.source e,?_⟩
  rw [along_comp,e.hom_inv_id_assoc]
  exact hy

theorem gluePair_eq {m : germOf X ⟶ germOf T} (h : Displays x (mapsBeforeGluing forgetArrow a b c))
    (hm : GluesBoundaryPairs b c m) (k : Displays y (along a m)) : gluePair o B D x = y := by
  obtain ⟨W,n,hn,hw⟩ := gluePair_rep o h
  have ha := mapsBeforeGluing_boundaryIdentifications o (outgoing_of_representsOutgoing h)
  obtain ⟨_,hb,_,e,d⟩ := mapsBeforeGluing_separation ha
  obtain ⟨i,hi⟩ := hn.compare hm ha.compact (outgoing_of_representsOutgoing hw).compact hb d e
  have hz : Displays (gluePair o B D x) (along (along a n) i.hom) := hw.transport i
  rw [hi] at hz
  exact hz.eq k

end Wormholes.Source.SmoothStack.GermRep.Bordism
