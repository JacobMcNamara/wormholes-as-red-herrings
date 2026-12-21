module

public import Wormholes.SpatialUnionConjugation
public import Wormholes.SpatialClosedBordismMonoid
public import Wormholes.SpatialDaggerComposition
public import Wormholes.SpatialTracePairing
public import Wormholes.SpatialSupertraceCyclicity
public import Wormholes.SpatialSupertraceUnion
public import Wormholes.SpatialGluingRelabel
public import Wormholes.SpatialCompositionUnion
public import Wormholes.SpatialBordismUnionAssoc
public import Wormholes.SpatialBordismUnionSymm
public import Wormholes.SpatialBordismUnionUnit
public import Wormholes.SpatialGluingCylinderContraction

/-!
# Constructing composition and traces on bordisms

Use the universal properties of gluing along a common boundary,
identifying two boundary components of one region, and disjoint
union. They give composition, super-trace and the tensor product.
The proofs descend these operations to isomorphism classes.
`ClosedModel` lets us identify the closed bordisms with a given
space of closed manifolds, or use the classes themselves.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "emptyBoundary" => Boundary.empty Component
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
variable {unionData : Union boundaryFunctor}

/-- The data used to construct composition, super-trace and the
dagger on bordisms. Gluing two bordisms gives composition.
Gluing the two ends of one self-bordism gives its super-trace (3.27).
The ordinary trace also inserts θ, as in (3.28). -/
structure Assembly (regionData : Realization boundaryFunctor componentFunctor) (forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor) (hermitianLaws : hermitianData.HermitianLaws)
    (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)) (unionData :
      Union boundaryFunctor) where
  twistExtension : TwistExtends boundaryFunctor hermitianData
  unions : regionData.Unions unionData
  closedUnderGluing : regionData.ClosedUnderGluing forgetArrow
  closedUnderSupertrace : regionData.ClosedUnderSupertrace forgetArrow
  conjugation : E ≌ E
  conjugateBoundary : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ conjugation.functor
  compatible : forgetArrow.BarSquare hermitianLaws conjugation conjugateBoundary
  respectsConjugation : regionData.RespectsConjugation regionConjugation conjugation conjugateBoundary

namespace Assembly

universe z
variable (assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData) {Closed :
  Type z} [Star Closed] [CommMonoid Closed]

/-- An identification of the bordisms ∅ ⟶ ∅ with the chosen
closed manifolds, preserving the empty manifold, multiplication and dagger. -/
structure ClosedModel (assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData)
    (Closed : Type z)
    [Star Closed] [CommMonoid Closed] where
  identify : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary) ≃ Closed
  initial : regionData.InitialEmpty forgetArrow (identify.symm 1)
  product : ∀ f g, identify (ClosedUnderGluing.compose assembly.closedUnderGluing f g) = identify f * identify g
  adjoint : ∀ f, identify (adjointBordism f) = star (identify f)

variable (C₀ : assembly.ClosedModel Closed)

def bordismGluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed where
  twistExtension := assembly.twistExtension
  conjugationDisjointUnion := assembly.respectsConjugation.conjugationDisjointUnion assembly.unions
  compose := ClosedUnderGluing.compose assembly.closedUnderGluing
  assoc := ClosedUnderGluing.assoc assembly.closedUnderGluing
  outgoing := ClosedUnderGluing.outgoing assembly.closedUnderGluing
  comp_relabel := ClosedUnderGluing.comp_relabel assembly.closedUnderGluing
  reflection := ClosedUnderGluing.reflection assembly.closedUnderGluing assembly.twistExtension
    (ClosedUnderGluing.conjugate assembly.closedUnderGluing assembly.respectsConjugation assembly.compatible)
  conjugate := ClosedUnderGluing.conjugate assembly.closedUnderGluing assembly.respectsConjugation
    assembly.compatible
  interchange := ClosedUnderGluing.interchange assembly.closedUnderGluing assembly.unions
  closed := C₀.identify
  closed_compose := C₀.product
  closed_dag := C₀.adjoint
  empty_compose := ClosedUnderGluing.empty_compose assembly.closedUnderGluing C₀.initial
  str f := C₀.identify (ClosedUnderSupertrace.supertrace assembly.closedUnderSupertrace f)
  str_empty f := congrArg C₀.identify (ClosedUnderSupertrace.supertrace_empty assembly.closedUnderSupertrace f)
  str_pair f g := (congrArg C₀.identify
    (ClosedUnderSupertrace.supertrace_pair assembly.closedUnderSupertrace assembly.closedUnderGluing
      assembly.unions f g)).trans (C₀.product _ _)
  cyclic f g := congrArg C₀.identify (ClosedUnderSupertrace.cyclic assembly.closedUnderSupertrace
    assembly.closedUnderGluing f g)
  cross f g := congrArg C₀.identify (ClosedUnderSupertrace.cross assembly.closedUnderSupertrace
    assembly.closedUnderGluing assembly.unions f g)
  ketBordism_pairing f g := congrArg C₀.identify (ClosedUnderSupertrace.ketBordism_pairing
    assembly.closedUnderSupertrace assembly.closedUnderGluing f g)
  ketBordism_comp := ClosedUnderGluing.ketBordism_comp assembly.closedUnderGluing assembly.unions
    assembly.twistExtension

theorem gluing : regionData.Gluing forgetArrow (assembly.bordismGluing C₀) := ClosedUnderGluing.isComposite
    assembly.closedUnderGluing

theorem coherent : (assembly.bordismGluing C₀).Coherent :=
  ⟨assembly.unions.symmetric,assembly.unions.associative,assembly.unions.unitLeft C₀.initial⟩

@[instance_reducible] def closedStar (hermitianData : Boundary.HermitianData Component) (hermitianLaws : hermitianData.HermitianLaws)
    (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)) :
      Star (BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary)) :=
      ⟨dagger hermitianData hermitianLaws regionConjugation⟩

def canonical {z₀ : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary)}
    (hz : regionData.InitialEmpty forgetArrow z₀) :
    letI := ClosedUnderGluing.closedMonoid assembly.closedUnderGluing hz
    letI := closedStar hermitianData hermitianLaws regionConjugation
    assembly.ClosedModel (BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary)) := by
  letI := ClosedUnderGluing.closedMonoid assembly.closedUnderGluing hz
  letI := closedStar hermitianData hermitianLaws regionConjugation
  exact ⟨Equiv.refl _, hz, fun _ _ => rfl, fun _ => rfl⟩

variable (K : (assembly.bordismGluing C₀).bordisms.Cylinders)

theorem six (A : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    (assembly.bordismGluing C₀).six K A r = K.cyl A (6*r) :=
  Gluing.six (assembly.gluing C₀) assembly.unions K A r hr

theorem cylinderContractions [TopologicalSpace Closed] (ht : K.Thermal) (hc :
    (assembly.bordismGluing C₀).Stable K) :
    Bordisms.CylinderContractions ((assembly.bordismGluing C₀).geometry K ht hc (assembly.coherent C₀)) :=
  Gluing.cylinderContractions (assembly.gluing C₀) assembly.unions K ht hc (assembly.coherent C₀)

end Assembly

end Realization

end Wormholes.Spatial.Germ.Outward
