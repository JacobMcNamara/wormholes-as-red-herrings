module

public import Wormholes.SourceGermIdentify

/-!
# The empty manifold and disjoint union as gluing along ∅
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

theorem full_representative (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)) :
    ∃ m : sources.ClosedXManifold, (ofPresentation.{u,v,h,v',u',z,k,w} o) m = f := by
  obtain ⟨m,h⟩ := sources.exists_presentation ((identify.{u,v,h,v',u',z,k,w} o) f)
  exact ⟨m,(identify.{u,v,h,v',u',z,k,w} o).injective ((identify_presentation o m).trans h)⟩

/-- Matching conditions for the empty boundary are vacuous. -/
def emptyGluing (sliceFunctor : Component ⥤ Slice sources boundaryModel) {U V : (shrink sources).Localization}
    (p : UnionCone U V) :
    BoundaryPushout (nil.{w} (sliceFunctor ⋙ Slice.forget sources boundaryModel) U)
      (nil (sliceFunctor ⋙ Slice.forget sources boundaryModel) V) where
  apex := p.apex
  leftMap := p.leftMap
  rightMap := p.rightMap
  match_ends := by rw [post_nil,post_nil]
  universal f g _ := p.universal f g

theorem identify_product (h : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.ClosedUnderGluing
    forgetArrow) (f g : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)) :
    (identify.{u,v,h,v',u',z,k,w} o) (h.compose f g) = (identify.{u,v,h,v',u',z,k,w} o) f *
      (identify.{u,v,h,v',u',z,k,w} o) g := by
  obtain ⟨m,rfl⟩ := full_representative o f
  obtain ⟨n,rfl⟩ := full_representative o g
  have hs := (h.isComposite _ _).on_cone (ofPresentation_boundary o n) (ofPresentation_boundary o m)
    (emptyGluing sliceFunctor (fullGerm_union n m))
  rw [post_nil,post_nil] at hs
  rw [identify_presentation,identify_presentation,mul_comm]
  exact identify_eq o (m := sources.sumPresentation n m) hs

end Bordism

end Wormholes.Source.SmoothStack.GermRep
