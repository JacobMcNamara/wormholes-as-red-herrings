module

public import Wormholes.SourceGermClosedProduct
public import Wormholes.SpatialClosedRepresentatives

/-!
# Closed 𝓧-manifolds as regions with empty boundary
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

open Realization
variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

def fullEntry (m : sources.ClosedXManifold) : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor := by
  let X := (wholeManifold sources).obj (sources.underlying m)
  let a : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X := nil (componentGerm) (germOf X)
  have h : BoundaryIdentifications a a := (boundaryIdentifications_empty_iff a a).mpr ⟨fullGerm_compact
    m,isOpen_univ⟩
  exact ⟨X,closedBoundary hermitianData,_,(outgoing_iff o (a := a) (b := a)).mpr h⟩

theorem fullEntry_class (m : sources.ClosedXManifold) :
    (present (R := (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction)
      ((outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).item (fullEntry o m))
      (𝟙 (closedBoundary hermitianData))) = (ofPresentation.{u,v,h,v',u',z,k,w} o) m := by
  apply Realization.Represents.eq _ (ofPresentation_boundary o m)
  refine ⟨(outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).item (fullEntry o m),𝟙 (closedBoundary
    hermitianData),Iso.refl _,rfl,?_⟩
  funext i
  rcases i with i | i <;> exact PEmpty.elim i

def closedSources : ClosedRepresentatives (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (fun i => ↥(sources.XStructureOnClosed i)) where
  region i x := (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).item (fullEntry o ⟨i,x⟩)
  boundaryIso _ _ := 𝟙 (closedBoundary hermitianData)
  covers U p := by
    obtain ⟨m,h⟩ := full_representative o
      (show BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData
        (Boundary.empty.{w} Component) (Boundary.empty.{w} Component) from present (R :=
        (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction) U p)
    exact ⟨m.1,m.2,(closed_present_iff _ _).mp ((fullEntry_class o m).trans h)⟩

theorem closedSources_class (i : CompactBase.{u} smoothModel) (x : sources.XStructureOnClosed i) :
    (identify.{u,v,h,v',u',z,k,w} o) ((closedSources o).asClosed i x) = sources.classOf i x :=
  (congrArg (identify.{u,v,h,v',u',z,k,w} o) (fullEntry_class o ⟨i,x⟩)).trans (identify_presentation o ⟨i,x⟩)

end Bordism

end Wormholes.Source.SmoothStack.GermRep
