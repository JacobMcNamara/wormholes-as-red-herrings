module

public import Wormholes.SourceSuccessiveGluing
public import Wormholes.SourceGermCatalogueUnion
public import Wormholes.SourceGermSumPoints

/-!
# Gluing two boundary components in one summand

Adjoining a disjoint region to a matched map preserves its point
relation and all germ identifications.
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

abbrev inclL (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    germOf X ⟶ germOf (GermRep.sum X Y) := (germSumCone hx hy).leftMap
abbrev inclR (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    germOf Y ⟶ germOf (GermRep.sum X Y) := (germSumCone hx hy).rightMap

theorem Displays.pair {x : OutgoingIsoClass (regions).restriction B}
    {y : OutgoingIsoClass (regions).restriction R}
    {a : BoundaryMaps sliceFunctor B X} {r : BoundaryMaps sliceFunctor R Y} (h : Displays x a) (k : Displays y r)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    Displays ((Bordism.union sliceFunctor).pair x y)
      (combine (along a (inclL hx hy)) (along r (inclR hx hy))) := by
  obtain ⟨p,hp⟩ := (unions sliceFunctor).pair h k
  have hq := hp.transport (p.compare (germSumCone hx hy))
  erw [post_join,← post_comp,← post_comp,p.compare_left,p.compare_right] at hq
  exact hq

variable (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) (ht : IsCompact T.carrier)

def extendSum (m : germOf Y ⟶ germOf T) : germOf (GermRep.sum X Y) ⟶ germOf (GermRep.sum X T) :=
  (germSumCone hx hy).desc (inclL hx ht) (m ≫ inclR hx ht)

theorem extendSum_left (m : germOf Y ⟶ germOf T) : inclL hx hy ≫ extendSum hx hy ht m = inclL hx ht :=
  (germSumCone hx hy).desc_left _ _

theorem extendSum_right (m : germOf Y ⟶ germOf T) : inclR hx hy ≫ extendSum hx hy ht m = m ≫ inclR hx ht :=
  (germSumCone hx hy).desc_right _ _

theorem GluesBoundaryPairs.adjoin {b c : BoundaryMaps sliceFunctor D Y} {m : germOf Y ⟶ germOf T}
    (h : GluesBoundaryPairs b c m) :
    GluesBoundaryPairs (along b (inclR hx hy)) (along c (inclR hx hy)) (extendSum hx hy ht m) := by
  have l (x : X.carrier) :
      point (extendSum hx hy ht m) (point (inclL hx hy) x) = point (inclL hx ht) x := by
    rw [← point_comp,extendSum_left]
  have r (y : Y.carrier) :
      point (extendSum hx hy ht m) (point (inclR hx hy) y) = point (inclR hx ht) (point m y) := by
    rw [← point_comp,extendSum_right,point_comp]
  constructor
  · rw [along_comp,along_comp,extendSum_right,← along_comp,← along_comp,h.agree]
  · intro z
    rcases germSumCone_cover hx ht z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,l x⟩
    · obtain ⟨u,rfl⟩ := h.onto y
      exact ⟨_,r u⟩
  · intro x y e
    have ne (u : X.carrier) (v : Y.carrier) :
        point (inclL hx ht) u ≠ point (inclR hx ht) (point m v) :=
      fun eq => disjoint_left.mp (germSumCone_disjoint hx ht) ⟨u,eq⟩ ⟨point m v,rfl⟩
    have lift {u v} (hu : IdentifiedBoundaryPoints b c u v) :
        IdentifiedBoundaryPoints (along b (inclR hx hy)) (along c (inclR hx hy))
          (point (inclR hx hy) u) (point (inclR hx hy) v) := by
      obtain ⟨i,z,rfl,rfl⟩ := hu
      exact ⟨i,z,point_comp _ _ _,point_comp _ _ _⟩
    rcases germSumCone_cover hx hy x with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
      rcases germSumCone_cover hx hy y with ⟨v,rfl⟩|⟨v,rfl⟩
    · erw [l,l] at e
      exact Or.inl (congrArg (point (inclL hx hy)) (germSumCone_left_injective hx ht e))
    · erw [l,r] at e
      exact (ne u v e).elim
    · erw [r,l] at e
      exact (ne v u e.symm).elim
    · erw [r,r] at e
      exact (h.fibers _ _ (germSumCone_right_injective hx ht e)).imp
        (congrArg (point (inclR hx hy))) (Or.imp lift lift)

theorem mapsBeforeGluing_isolate (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X)
    (r : BoundaryMaps sliceFunctor R X) (b c : BoundaryMaps sliceFunctor D X) :
    reindexEdges (isolate hermitianData B R D) (mapsBeforeGluing forgetArrow (combine a r) b c) =
      combine a (mapsBeforeGluing forgetArrow r b c) := by
  unfold isolate reindexEdges mapsBeforeGluing
  erw [← pull_associate a r (combine b (incomingAsOutgoing forgetArrow c)),← pull_comp,
    IsIso.inv_hom_id,pull_id]

theorem gluePair_disjoint [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor :=
    sliceFunctor) forgetArrow)
    (x : OutgoingIsoClass (regions).restriction B) (y : OutgoingIsoClass (regions).restriction
      (BoundaryBeforeGluing hermitianData R D)) :
    gluePair o (B.sum R) D (relabelBoundary (isolate hermitianData B R D)
      ((Bordism.union sliceFunctor).pair x y)) =
      (Bordism.union sliceFunctor).pair x (gluePair o R D y) := by
  obtain ⟨X,a,ha,oa⟩ := has_outgoing x
  obtain ⟨Y,r,b,c,h⟩ := has_mapsBeforeGluing forgetArrow y
  obtain ⟨T,m,hm,k⟩ := gluePair_rep o h
  have hx := oa.compact
  have hy := (outgoing_of_representsOutgoing h).compact
  have ht := (outgoing_of_representsOutgoing k).compact
  have hxy := Displays.pair ha h hx hy
  have eq : along (mapsBeforeGluing forgetArrow r b c) (inclR hx hy) = mapsBeforeGluing forgetArrow (along r
    (inclR hx hy))
      (along b (inclR hx hy)) (along c (inclR hx hy)) := mapsBeforeGluing_post forgetArrow _ _ _ _
  rw [eq] at hxy
  apply gluePair_eq o (hxy.relabelBoundary _ _ (mapsBeforeGluing_isolate forgetArrow _ _ _ _))
    (hm.adjoin hx hy ht)
  rw [combine_along,along_comp,along_comp,extendSum_left,extendSum_right,← along_comp r]
  exact Displays.pair ha k hx ht

end Wormholes.Source.SmoothStack.GermRep.Bordism
