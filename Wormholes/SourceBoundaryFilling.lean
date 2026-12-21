module

public import Wormholes.SourceRegionWithBoundary
public import Wormholes.SourceGermBar
public import Wormholes.SourceGermOperations

/-!
# Euclidean preparations and their overlaps (4.1)–(4.4)

A representative M : ∅ ⟶ B has a compact region and an identification
of its whole boundary with B, including the germs of spacetime.
All components are outgoing. To form M₁† ∘ M₂, glue M₂ to the
conjugate of M₁ using ρ_B on each component of B.

We can specify this closed 𝓧-isomorphism class on representatives
before constructing the dagger on bordisms or choosing time
translations. `UnitaryStructure.pairing` later proves agreement with
composition of bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

local notation "germOf" => Functor.obj (germs sources)

namespace Bordism

open Wormholes.Spatial Germ Outward Outward.ComponentMaps
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

/-- A representative of a bordism M : ∅ ⟶ B in (4.1). -/
structure Filling (sliceFunctor : Component ⥤ Slice sources boundaryModel) (B : Boundary.{w} Component) where
  region : sources.GermRep
  boundaryMaps : BoundaryMaps sliceFunctor B region
  outward : OutgoingBoundary boundaryMaps

namespace Filling

variable (conjugation : sources.Conjugation)

/-- For each connected B we need the map of germs underlying
ρ_B : B ⟶ B̄^∨. The arrow of time has been forgotten here. -/
abbrev Reflection (conjugation : sources.Conjugation) (sliceFunctor : Component ⥤ Slice sources boundaryModel) :=
  ∀ X : Component, germOf (sliceFunctor.obj X).germRep ⟶ conjugation.germBar.obj (germOf (sliceFunctor.obj
    X).germRep)

def reflected (ρ : Reflection conjugation sliceFunctor) (x : Filling sliceFunctor B) :
    BoundaryMaps sliceFunctor B (conjugation.barGermRep.obj x.region) :=
  fun i => ρ (B.piece i) ≫ conjugation.germBar.map (x.boundaryMaps i)

/-- The class c is the overlap ⟨x | y⟩_Bord = x† ∘ y. The
coproduct `boundaryUnion` lets us glue along B all at once. -/
def IsOverlap (ρ : Reflection conjugation sliceFunctor) (boundaryUnion : BoundaryUnion (boundaryComponents
    sliceFunctor B))
    (x y : Filling sliceFunctor B) (closedClass₁ : sources.ClosedIsoClass) : Prop :=
  GluedClass (X := y.region) (Y := conjugation.barGermRep.obj x.region)
    (boundaryUnion.desc y.boundaryMaps) (boundaryUnion.desc (x.reflected conjugation ρ)) closedClass₁

theorem IsOverlap.unique {conjugation : sources.Conjugation} {ρ : Reflection conjugation sliceFunctor}
    {boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)}
    {x y : Filling sliceFunctor B} {closedClass₁ closedClass₂ : sources.ClosedIsoClass}
      (h : x.IsOverlap conjugation ρ boundaryUnion y closedClass₁)
      (k : x.IsOverlap conjugation ρ boundaryUnion y closedClass₂) :
    closedClass₁ = closedClass₂ :=
  GluedClass.unique h k

/-- Axiom 4.5 with representatives of the closed 𝓧-manifolds.
In the presence of reality the quadratic form is real, so here
we test its real part. See `HigherSheaf.Axioms.iff_descends`. -/
def ReflectionPositive (ρ : Reflection conjugation sliceFunctor) (ζ : ∀ m, sources.XStructureOnClosed m →
    ℂ) : Prop :=
  ∀ (B : Boundary.{w} Component) (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B)) (n : ℕ)
    (x : Fin n → Filling sliceFunctor B)
    (m : Fin n → Fin n → CompactBase.{u} smoothModel) (a : ∀ i j, sources.XStructureOnClosed (m i j)),
    (∀ i j, (x i).IsOverlap conjugation ρ boundaryUnion (x j) (sources.classOf (m i j) (a i j))) →
      ∀ c : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (c i) * c j * ζ (m i j) (a i j)).re

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  (rev : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

theorem boundaryIdentifications (x : Filling sliceFunctor B) :
    BoundaryIdentifications (sliceFunctor := sliceFunctor) (B := Boundary.empty.{w} Component) (X := x.region)
      (nil (componentGerm) (germOf x.region)) x.boundaryMaps := by
  refine ⟨x.outward.compact,embedded_empty _,x.outward.embedded,
    fun i => PEmpty.elim i,x.outward.sides,?_,?_⟩
  · erw [boundaryImage_empty]
    exact disjoint_bot_left
  · erw [boundaryImage_empty,empty_union]
    exact x.outward.boundary

def Represents (forgetArrow : ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources
    boundaryModel)) (x : Filling sliceFunctor B)
    (f : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData (Boundary.empty.{w}
      Component) B) : Prop :=
  (outgoingRegions sliceFunctor).realization.Represents forgetArrow f (nil (componentGerm)
    (germOf x.region)) x.boundaryMaps

include rev in
theorem represents (x : Filling sliceFunctor B) : ∃ f, x.Represents forgetArrow f :=
  exists_bordism rev x.boundaryIdentifications

include rev in
theorem exists_rep (f : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData
    (Boundary.empty.{w} Component) B) :
    ∃ x : Filling sliceFunctor B, x.Represents forgetArrow f := by
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications rev f
  have ea : a = nil (componentGerm) (germOf X) := funext fun i => PEmpty.elim i
  subst a
  refine ⟨⟨X,b,h.compact,h.outgoingEmbedded,h.outgoing,?_⟩,hf⟩
  erw [h.boundary,boundaryImage_empty,empty_union]

end Filling
end Bordism
end Wormholes.Source.SmoothStack.GermRep
