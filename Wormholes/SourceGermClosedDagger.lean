module

public import Wormholes.SourceGermClosedProduct
public import Wormholes.SourceGermBar
public import Wormholes.SpatialGluingConjugation
public import Wormholes.SpatialOutwardDagger

/-!
# The dagger of a closed 𝓧-manifold is its conjugate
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

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {conjugation : sources.Conjugation}
  {δ : hermitianData.bar ⋙ (sliceFunctor ⋙ Slice.forget sources boundaryModel) ≅ (sliceFunctor ⋙ Slice.forget
    sources boundaryModel) ⋙ conjugation.germReflection.functor}
  {regionConjugation : RegionConjugation (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    (Boundary.map hermitianData.bar)}

/-- With empty boundary all changes of coorientation and Hermitian
boundary identifications are changes of the unique empty family of restrictions. -/
theorem identify_dagger (r : hermitianData.HermitianLaws)
    (hm : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.RespectsConjugation (hermitianData :=
      hermitianData) regionConjugation conjugation.germReflection δ)
    (f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData
      (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)) : (identify.{u,v,h,v',u',z,k,w} o)
      (dagger hermitianData r regionConjugation f) = conjugation.onClasses ((identify.{u,v,h,v',u',z,k,w}
      o) f) := by
  obtain ⟨n,rfl⟩ := full_representative o f
  rw [identify_presentation]
  change _ = sources.classOf (conjugation.onPresentation n).1 (conjugation.onPresentation n).2
  apply identify_eq (m := conjugation.onPresentation n)
  rw [dagger_eq]
  unfold Realization.Represents
  have h := ofPresentation_boundary.{u,v,h,v',u',z,k,w} o n
  unfold Realization.Represents at h
  apply (hm.conj h).relabelBoundary
  funext i
  rcases i with i|i <;> exact PEmpty.elim i

end Bordism

end Wormholes.Source.SmoothStack.GermRep
