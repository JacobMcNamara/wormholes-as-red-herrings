module

public import Wormholes.SourceUnitary
public import Wormholes.SourceGermClosedDagger

/-!
# Closed 𝓧-manifolds up to 𝓧-isomorphism

The product on bordisms ∅ → ∅ is composition along the empty
boundary, hence disjoint union of the closed 𝓧-manifolds.
The adjoint acts on these classes by conjugation.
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


local notation "emptyBoundary" => Boundary.empty Component

theorem gluedAlongBoundary_empty (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    GluedAlongBoundary (D := Boundary.empty.{w} Component) (blank sliceFunctor X) (blank sliceFunctor Y)
      (inclL hx hy) (inclR hx hy) :=
  ⟨funext fun i => PEmpty.elim i, germSumCone_left_injective hx hy,
    germSumCone_right_injective hx hy, germSumCone_cover hx hy,
    fun x y e => (disjoint_left.mp (germSumCone_disjoint hx hy) ⟨x,e⟩ ⟨y,rfl⟩).elim⟩

variable [LocallyCompactSpace ModelSpace]

theorem identify_compose (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    (f g : XBordism sliceFunctor hermitianData (Boundary.empty.{w} Component) (emptyBoundary)) :
    identify o ((gluingAction o).compose f g) = identify o f * identify o g := by
  obtain ⟨m,rfl⟩ := full_representative o f
  obtain ⟨n,rfl⟩ := full_representative o g
  have hn := fullGerm_compact n
  have hm := fullGerm_compact m
  have h := compose_rep (g := ofPresentation.{u,v,h,v',u',z,k,w} o m)
    o (ofPresentation_boundary o n) (ofPresentation_boundary o m)
    (gluedAlongBoundary_empty sliceFunctor hn hm) (sum_compact hn hm)
  rw [identify_presentation,identify_presentation,mul_comm]
  apply identify_eq (m := sources.sumPresentation n m)
  let e := eqToIso (congrArg (germs sources).obj (sum_wholeManifold (sources.underlying n)
    (sources.underlying m)))
  have k := h.transport e
  erw [blank_eq (along _ _),blank_eq (along _ _)] at k
  unfold blank at k
  erw [post_nil] at k
  exact k

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et

variable (comm : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime ⋙
  hermitianData.bar)
  (herm : hermitianData.ConjugatesRho comm) (boundaryTwistsExtend : BoundaryTwistsExtend.{u,v,h,v',u',z,k,w}
    sliceFunctor hermitianData)
local notation "𝒰" => unitary sliceFunctor conjugation hermitianData eb et comm herm boundaryTwistsExtend

/-- The empty manifold and disjoint union are preserved. -/
def closedEquiv : (𝒰).Closed ≃* sources.ClosedIsoClass where
  toEquiv := identify (reversesArrow)
  map_mul' := identify_compose (reversesArrow)

theorem closedEquiv_star (x : (𝒰).Closed) :
    closedEquiv sliceFunctor conjugation hermitianData eb et comm herm boundaryTwistsExtend (star x) =
      conjugation.onClasses (closedEquiv sliceFunctor conjugation hermitianData eb et comm herm
        boundaryTwistsExtend x) :=
  identify_dagger (reversesArrow) (𝒰).hermitianLaws (respectsConjugation sliceFunctor conjugation hermitianData
    eb) x

theorem closedEquiv_presentation (n : sources.ClosedXManifold) :
    closedEquiv sliceFunctor conjugation hermitianData eb et comm herm boundaryTwistsExtend (ofPresentation
      (reversesArrow) n) = sources.classOf n.1 n.2 :=
  identify_presentation (reversesArrow) n

end Wormholes.Source.SmoothStack.GermRep.Bordism
