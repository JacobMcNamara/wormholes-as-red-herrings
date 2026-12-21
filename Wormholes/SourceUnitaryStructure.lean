module

public import Wormholes.SourceHermitianDomain
public import Wormholes.SourceAllBoundaryIdentifications
public import Wormholes.SourceOverlapComposition

/-!
# A choice of unitary structure for 𝓧 (§§3.2–3.2.1)

Choose conjugation and the admissible Hermitian structures ρ_B on
connected spatial 𝓧-manifolds. Reflection fixes B pointwise. The
isomorphisms of the resulting pairs (B,ρ_B) are precisely the unitary
𝓧-isomorphisms. Forgetting ρ_B still leaves the germ of spacetime
and the arrow of time.

There is a separate requirement on *every* 𝓧-bordism N : A ⟶ B.
The twists of all boundary components must extend simultaneously across N.
This is the geometric form of θ_B ∘ N = N ∘ θ_A, (3.23)–(3.24).
`category` constructs the unitary bordism category by gluing. Local
time translations are chosen separately in `UnitaryGeometry`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


/-- The geometric part of the choice, before selecting local translations. -/
structure UnitaryStructure (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (boundaryModel :
    Set ModelSpace) where
  conjugation : sources.Conjugation
  hermitian : HermitianChoice.OnSlices conjugation boundaryModel
  fixes : hermitian.FixesSlices
  /-- For each bordism, a single 𝓧-automorphism induces the twists
  on all its boundary components, (3.23)–(3.24). -/
  boundaryTwistsExtend : BoundaryTwistsExtend.{u,v,h,v',u',_,_,w} hermitian.inclusion hermitian.data

namespace UnitaryStructure

variable (unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel)

/-- A connected spatial 𝓧-manifold B with admissible ρ_B.
Arrows in this groupoid are unitary isomorphisms. -/
abbrev HermitianSlice := unitaryStructure.hermitian.Object
/-- Forget ρ_B, keeping the germ of spacetime and the arrow of time. -/
abbrev forgetHermitian := unitaryStructure.hermitian.inclusion
abbrev data := unitaryStructure.hermitian.data
/-- Finite disjoint unions of these objects, including ∅. -/
abbrev Boundaries := Boundary.{w} unitaryStructure.HermitianSlice
abbrev empty : unitaryStructure.Boundaries := Boundary.empty _
/-- The canonical identification of the germs underlying B and B^∨
when we forget the arrow of time. -/
abbrev forgetArrowOfTime := Bordism.forgetArrowOfTime unitaryStructure.data unitaryStructure.forgetHermitian
    unitaryStructure.hermitian.reverseArrowOfTime_inclusion
theorem reverses : Reverses (sliceFunctor := unitaryStructure.forgetHermitian)
    unitaryStructure.forgetArrowOfTime :=
  forgetArrowOfTime_reverses _ _ _

/-- A bordism B ⟶ D up to 𝓧-isomorphism respecting the boundary
identifications. The notation `B ⟶ D` in Lean itself denotes a
unitary isomorphism in the spatial groupoid. -/
abbrev Bordism (B D : unitaryStructure.Boundaries) := XBordism unitaryStructure.forgetHermitian
    unitaryStructure.data B D

abbrev reflection : Filling.Reflection unitaryStructure.conjugation unitaryStructure.forgetHermitian :=
  fun i => (unitaryStructure.hermitian.germ i).hom

theorem reflection_eq :
    rhoGerm unitaryStructure.conjugation unitaryStructure.data unitaryStructure.hermitian.bar_inclusion
      unitaryStructure.hermitian.reverseArrowOfTime_inclusion = unitaryStructure.reflection :=
  funext unitaryStructure.hermitian.rho_germ

variable [LocallyCompactSpace ModelSpace]

/-- The unitary bordism category on these spatial manifolds.
Each bordism uses all boundary identifications allowed by §3.1. -/
def category :
    UnitaryBordism (outgoingRegions.{u,v,h,v',u',_,_,w} unitaryStructure.forgetHermitian).restriction
      unitaryStructure.data :=
  unitary unitaryStructure.forgetHermitian unitaryStructure.conjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    unitaryStructure.hermitian.commute unitaryStructure.hermitian.conjugates
      unitaryStructure.boundaryTwistsExtend

def closed : unitaryStructure.category.Closed ≃* sources.ClosedIsoClass :=
  closedEquiv unitaryStructure.forgetHermitian unitaryStructure.conjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    unitaryStructure.hermitian.commute unitaryStructure.hermitian.conjugates
      unitaryStructure.boundaryTwistsExtend

theorem closed_star (x : unitaryStructure.category.Closed) :
    unitaryStructure.closed (star x) = unitaryStructure.conjugation.onClasses (unitaryStructure.closed x) :=
  closedEquiv_star unitaryStructure.forgetHermitian unitaryStructure.conjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion unitaryStructure.hermitian.reverseArrowOfTime_inclusion
    unitaryStructure.hermitian.commute unitaryStructure.hermitian.conjugates
      unitaryStructure.boundaryTwistsExtend x

theorem closed_presentation (n : sources.ClosedXManifold) :
    unitaryStructure.closed (ofPresentation unitaryStructure.reverses n) = sources.classOf n.1 n.2 :=
  identify_presentation unitaryStructure.reverses n

theorem pairing {B : unitaryStructure.Boundaries} (boundaryUnion : BoundaryUnion (boundaryComponents
    unitaryStructure.forgetHermitian B))
    {x y : Filling unitaryStructure.forgetHermitian B} {f g : unitaryStructure.Bordism unitaryStructure.empty B}
    (hx : x.Represents unitaryStructure.forgetArrowOfTime f)
      (hy : y.Represents unitaryStructure.forgetArrowOfTime g) (closedClass : sources.ClosedIsoClass) :
    x.IsOverlap unitaryStructure.conjugation unitaryStructure.reflection boundaryUnion y closedClass ↔
      closedClass = unitaryStructure.closed (unitaryStructure.category.bordisms.reflection.overlap (B :=
        B) f g) := by
  rw [← unitaryStructure.reflection_eq]
  exact isOverlap_iff unitaryStructure.forgetHermitian unitaryStructure.conjugation unitaryStructure.data
    unitaryStructure.hermitian.bar_inclusion
    unitaryStructure.hermitian.reverseArrowOfTime_inclusion unitaryStructure.hermitian.hermitianLaws
      boundaryUnion hx hy closedClass

end UnitaryStructure
end Wormholes.Source.SmoothStack
