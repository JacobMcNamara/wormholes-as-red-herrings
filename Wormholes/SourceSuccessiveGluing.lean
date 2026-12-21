module

public import Wormholes.SourceGluingChangeBoundaryIso

/-!
# Successive gluings of boundary components

Gluing two disjoint families of boundary components successively
gives the same 𝓧-isomorphism class relative to the remaining
boundary as gluing them simultaneously.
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

theorem combine_along (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) (m : germOf X ⟶
    germOf T) :
    along (combine a b) m = combine (along a m) (along b m) := by
  funext i
  cases i <;> rfl

theorem mapsBeforeGluing_merge (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X)
    (b c : BoundaryMaps sliceFunctor D X) (d e : BoundaryMaps sliceFunctor R X) :
    reindexEdges (merge hermitianData B D R) (mapsBeforeGluing forgetArrow a (combine b d) (combine c e)) =
      mapsBeforeGluing forgetArrow (mapsBeforeGluing forgetArrow a b c) d e := by
  unfold mapsBeforeGluing reindexEdges combine incomingAsOutgoing
  erw [merge,pull_comp,pull_pair,pull_id,shuffle,pull_comp,pull_pair,pull_id,
    forgetArrow.incoming_join,pull_middle,pull_associate]

theorem boundaryImage_mapsBeforeGluing (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm))
    (a : BoundaryMaps sliceFunctor B X) (b c : BoundaryMaps sliceFunctor D X) :
    boundaryImage (mapsBeforeGluing forgetArrow a b c) = boundaryImage a ∪ (boundaryImage b ∪ boundaryImage
      c) := by
  unfold mapsBeforeGluing
  erw [boundaryImage_join a (combine b (incomingAsOutgoing forgetArrow c)),boundaryImage_join b
    (incomingAsOutgoing forgetArrow c),
    boundaryImage_incoming forgetArrow c]

variable {a : BoundaryMaps sliceFunctor B X} {b c : BoundaryMaps sliceFunctor D X}
  {d e : BoundaryMaps sliceFunctor R X}
  {m : (germs sources).obj X ⟶ (germs sources).obj T} {n : (germs sources).obj T ⟶ (germs sources).obj W}

theorem GluesBoundaryPairs.iterate (h : GluesBoundaryPairs d e m) (k : GluesBoundaryPairs (along b m)
    (along c m) n)
    (hd : Disjoint (boundaryImage b ∪ boundaryImage c) (boundaryImage d))
    (he : Disjoint (boundaryImage b ∪ boundaryImage c) (boundaryImage e)) :
    GluesBoundaryPairs (combine b d) (combine c e) (m ≫ n) := by
  constructor
  · rw [combine_along,combine_along,← along_comp b,← along_comp c,k.agree,
      ← along_comp d,← along_comp e,h.agree]
  · intro z
    obtain ⟨y,rfl⟩ := k.onto z
    obtain ⟨x,rfl⟩ := h.onto y
    exact ⟨x,point_comp m n x⟩
  · intro x y hx
    rw [point_comp,point_comp] at hx
    have first {u v} (hv : IdentifiedBoundaryPoints d e u v) :
        IdentifiedBoundaryPoints (combine b d) (combine c e) u v := by
      obtain ⟨i,z,h₁,h₂⟩ := hv
      exact ⟨.inr i,z,h₁,h₂⟩
    have second {u v} (hv : IdentifiedBoundaryPoints (along b m) (along c m) (point m u) (point m v)) :
        IdentifiedBoundaryPoints (combine b d) (combine c e) u v := by
      obtain ⟨i,z,h₁,h₂⟩ := hv
      have hu : (point (b i) z).val ∈ boundaryImage b ∪ boundaryImage c :=
        Or.inl (boundaryImage_mem b i ⟨z,rfl⟩)
      have hw : (point (c i) z).val ∈ boundaryImage b ∪ boundaryImage c :=
        Or.inr (boundaryImage_mem c i ⟨z,rfl⟩)
      change point (b i ≫ m) z = _ at h₁
      change point (c i ≫ m) z = _ at h₂
      rw [point_comp] at h₁ h₂
      exact ⟨.inl i,z,h.single (disjoint_left.mp hd hu) (disjoint_left.mp he hu) h₁,
        h.single (disjoint_left.mp hd hw) (disjoint_left.mp he hw) h₂⟩
    rcases k.fibers _ _ hx with r|r
    · exact (h.fibers _ _ r).imp_right (Or.imp first first)
    · exact Or.inr (r.imp second second)

theorem gluePair_iterate [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor :=
    sliceFunctor) forgetArrow)
    (B D R : Boundary.{w} Component) (x : OutgoingIsoClass (regions).restriction (BoundaryBeforeGluing
      hermitianData (BoundaryBeforeGluing hermitianData B D) R)) :
    gluePair o B (D.sum R) (relabelBoundary (merge hermitianData B D R) x) =
      gluePair o B D (gluePair o (BoundaryBeforeGluing hermitianData B D) R x) := by
  obtain ⟨X,u,d,e,h⟩ := has_mapsBeforeGluing forgetArrow x
  obtain ⟨a,b,c,rfl⟩ := mapsBeforeGluing_cases forgetArrow u
  obtain ⟨T,m,hm,hy⟩ := gluePair_rep o h
  obtain ⟨_,_,hd,he,_⟩ := mapsBeforeGluing_separation (mapsBeforeGluing_boundaryIdentifications o
    (outgoing_of_representsOutgoing h))
  rw [boundaryImage_mapsBeforeGluing] at hd he
  have eq : along (mapsBeforeGluing forgetArrow a b c) m = mapsBeforeGluing forgetArrow (along a m) (along b m)
    (along c m) :=
    mapsBeforeGluing_post forgetArrow a b c m
  rw [eq] at hy
  obtain ⟨W,n,hn,hz⟩ := gluePair_rep o hy
  rw [along_comp] at hz
  exact gluePair_eq o (h.relabelBoundary _ _ (mapsBeforeGluing_merge forgetArrow a b c d e))
    (hm.iterate hn (hd.mono_left subset_union_right) (he.mono_left subset_union_right)) hz

end Wormholes.Source.SmoothStack.GermRep.Bordism
