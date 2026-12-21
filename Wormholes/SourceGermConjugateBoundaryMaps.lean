module

public import Wormholes.SourceGermBarSides
public import Wormholes.SourceGermBarPoints
public import Wormholes.SourceBoundaryMaps
public import Wormholes.SpatialConjugateBoundaryMaps

/-!
# Conjugation of outgoing boundary identifications

Conjugating the 𝓧-structure preserves the arrow of time on every
component. The boundary identifications therefore give outgoing
boundary identifications on the conjugate region.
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
variable {X Y S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set

universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

def PreservesFuture (conjugation : sources.Conjugation) (b : Component ⥤ Component)
    (δ : b ⋙ (componentGerm) ≅ (componentGerm) ⋙ conjugation.germReflection.functor) : Prop :=
  ∀ i : Component, CarriesSide (S := (sliceFunctor.obj (b.obj i)).germRep)
    (X := conjugation.barGermRep.obj (sliceFunctor.obj i).germRep) (δ.hom.app i)
    (sliceFunctor.obj (b.obj i)).sides.future (conjugation.barSet (sliceFunctor.obj i).germRep
      (sliceFunctor.obj i).sides.future)

variable (conjugation : sources.Conjugation) (b : Component ⥤ Component)
  (δ : b ⋙ (sliceFunctor ⋙ Slice.forget sources boundaryModel) ≅ (sliceFunctor ⋙ Slice.forget sources
    boundaryModel) ⋙ conjugation.germReflection.functor)
local notation "γ" => ComponentMaps.conjugate conjugation.germReflection b (componentGerm) δ (A := B)
  (M := germOf X)
local notation "B'" => Functor.obj (Boundary.map b) B

private theorem injective_conjugate (e : germOf S ≅ germOf (conjugation.barGermRep.obj Y)) (f : germOf Y ⟶
    germOf X)
    (h : Function.Injective (point f)) :
    Function.Injective (point (X := S) (Y := conjugation.barGermRep.obj X) (e.hom ≫
      conjugation.germBar.map f)) := by
  intro x y he
  have d := congrArg (conjugation.subsetHomeo X) he
  erw [point_comp,point_comp,conjugation.bar_point,conjugation.bar_point] at d
  exact (homeomorph e).injective ((conjugation.subsetHomeo Y).injective (h d))

theorem spatialImage_conjugate (a : BoundaryMaps sliceFunctor B X) (i : B.Index) :
    spatialImage (S := (boundaryComponents sliceFunctor (B') i).germRep) (X := conjugation.barGermRep.obj X)
      (γ a i) =
      (conjugation.baseHomeo X) ⁻¹' spatialImage (S := (boundaryComponents sliceFunctor B i).germRep) (X := X)
        (a i) :=
  (spatialImage_pre_iso (S := (boundaryComponents sliceFunctor (B') i).germRep)
    (X := conjugation.barGermRep.obj (boundaryComponents sliceFunctor B i).germRep)
      (Y := conjugation.barGermRep.obj X)
    (δ.app (B.piece i)) (conjugation.germBar.map (a i))).trans (conjugation.bar_image (a i))

theorem boundaryImage_conjugate (a : BoundaryMaps sliceFunctor B X) :
    boundaryImage (sliceFunctor := sliceFunctor) (B := B') (X := conjugation.barGermRep.obj X) (γ a) =
      (conjugation.baseHomeo X) ⁻¹' boundaryImage a := by
  unfold boundaryImage
  rw [preimage_iUnion]
  exact iUnion_congr (spatialImage_conjugate conjugation b δ a)

theorem Embedded.conjugate {a : BoundaryMaps sliceFunctor B X} (h : Embedded a) :
    Embedded (sliceFunctor := sliceFunctor) (B := B') (X := conjugation.barGermRep.obj X) (γ a) := by
  constructor
  · intro i
    exact injective_conjugate conjugation (S := (boundaryComponents sliceFunctor (B') i).germRep)
      (Y := (boundaryComponents sliceFunctor B i).germRep) (X := X) (δ.app (B.piece i)) (a i) (h.inj i)
  · intro i j hij
    erw [spatialImage_conjugate conjugation b δ a i,spatialImage_conjugate conjugation b δ a j]
    exact (h.disjoint hij).preimage (conjugation.baseHomeo X)

variable {conjugation b δ}

theorem OutgoingBoundary.conjugate {a : BoundaryMaps sliceFunctor B X} (h : OutgoingBoundary a)
    (hd : PreservesFuture (sliceFunctor := sliceFunctor) conjugation b δ) :
    OutgoingBoundary (sliceFunctor := sliceFunctor) (B := B') (X := conjugation.barGermRep.obj X) (γ a) where
  compact := (conjugation.baseHomeo X).isCompact_preimage.mpr h.compact
  embedded := h.embedded.conjugate conjugation b δ
  sides i := (conjugation.omitsSide (h.sides i)).pre (hd (B.piece i))
  boundary := by
    rw [boundaryImage_conjugate, conjugation.bar_carrier, ← Homeomorph.preimage_frontier, h.boundary]

end Bordism

end Wormholes.Source.SmoothStack.GermRep
