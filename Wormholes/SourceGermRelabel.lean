module

public import Wormholes.SourceBoundaryMaps

/-!
# Changing the identification of an outgoing boundary

Permute the components and precompose on each component with
an 𝓧-isomorphism preserving the arrow of time. The maps of germs
of spacetime remain embeddings with the same union of images
in the boundary.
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
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

theorem spatialImage_pull (u : D ⟶ B) (a : BoundaryMaps sliceFunctor B X) (i : D.Index) :
    spatialImage (S := (boundaryComponents sliceFunctor D i).germRep) (X := X)
      (ComponentMaps.pull (componentGerm) u a i) =
    spatialImage (S := (boundaryComponents sliceFunctor B (u.indexEquiv i)).germRep) (X := X)
      (a (u.indexEquiv i)) :=
  spatialImage_pre_iso (S := (boundaryComponents sliceFunctor D i).germRep) (X :=
    (boundaryComponents sliceFunctor B (u.indexEquiv i)).germRep)
    (Y := X) (sliceFunctor.map (u.onPiece i).hom).iso (a (u.indexEquiv i))

theorem boundaryImage_pull (u : D ⟶ B) (a : BoundaryMaps sliceFunctor B X) :
    boundaryImage (sliceFunctor := sliceFunctor) (B := D) (X := X) (ComponentMaps.pull (componentGerm) u a) =
      boundaryImage a := by
  refine Eq.trans ?_ (u.indexEquiv.surjective.iUnion_comp (fun j =>
    spatialImage (S := (boundaryComponents sliceFunctor B j).germRep) (X := X) (a j)))
  exact iUnion_congr (spatialImage_pull u a)

variable {a : BoundaryMaps sliceFunctor B X}

theorem Embedded.relabel (h : Embedded a) (u : D ⟶ B) :
    Embedded (sliceFunctor := sliceFunctor) (B := D) (X := X) (ComponentMaps.pull (componentGerm) u a) := by
  constructor
  · intro i x y e
    let v : germOf (boundaryComponents sliceFunctor D i).germRep ≅ germOf (boundaryComponents sliceFunctor B
      (u.indexEquiv i)).germRep :=
      (sliceFunctor.map (u.onPiece i).hom).iso
    change point (v.hom ≫ a (u.indexEquiv i)) x = point (v.hom ≫ a (u.indexEquiv i)) y at e
    rw [point_comp,point_comp] at e
    exact (homeomorph v).injective (h.inj (u.indexEquiv i) e)
  · intro i j hij
    rw [spatialImage_pull,spatialImage_pull]
    exact h.disjoint (u.indexEquiv.injective.ne hij)

theorem OutgoingBoundary.relabel (h : OutgoingBoundary a) (u : D ⟶ B) :
    OutgoingBoundary (sliceFunctor := sliceFunctor) (B := D) (X := X) (ComponentMaps.pull (componentGerm) u
      a) where
  compact := h.compact
  embedded := h.embedded.relabel u
  sides i := (h.sides (u.indexEquiv i)).pre (Slice.carries_future (sliceFunctor.map (u.onPiece i).hom))
  boundary := h.boundary.trans (boundaryImage_pull u a).symm

end Bordism

end Wormholes.Source.SmoothStack.GermRep
