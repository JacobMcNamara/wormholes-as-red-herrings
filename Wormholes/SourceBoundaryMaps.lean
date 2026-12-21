module

public import Wormholes.SourceGermSlice
public import Wormholes.SourceGermFamilyMap
public import Wormholes.SourceGermChartBoundary
public import Wormholes.SpatialOutgoingBoundaryIdentifications
public import Wormholes.SpatialBoundaryIdentifications

/-!
# Boundary identifications of a bordism (§3.1)

For N : B ⟶ D we need a compact region X in an ambient 𝓧-manifold
and identifications of the incoming and outgoing parts of ∂X
with B and D. The spatial objects specify the germ of spacetime
and the arrow of time on each component. The functor L retains
exactly these data, forgetting any Hermitian structure.

`BoundaryMaps` gives a map of germs into the region for each
component. `BoundaryIdentifications` imposes the geometric conditions.
At B the region occupies the future side, and at D the past side.
These conditions imply the local half-space model at every boundary
point by `BoundaryIdentifications.regular`.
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

/-- One map of germs of spacetime into X for each component of B.
Embeddedness and the condition on sides are imposed separately. -/
abbrev BoundaryMaps (sliceFunctor : Component ⥤ Slice sources boundaryModel) (B : Boundary.{w} Component)
    (X : sources.GermRep) :=
  ∀ i : B.Index, germOf (sliceFunctor.obj (B.piece i)).germRep ⟶ germOf X

abbrev boundaryComponents (sliceFunctor : Component ⥤ Slice sources boundaryModel) (B : Boundary.{w} Component)
    (i : B.Index) : CoorientedGermRep sources :=
  (sliceFunctor.obj (B.piece i)).toCoorientedGermRep

/-- The union of the images of all the components of B in X. -/
def boundaryImage (a : BoundaryMaps sliceFunctor B X) : Set X.ambient.base.space :=
  ⋃ i, spatialImage (X := X) (S := (boundaryComponents sliceFunctor B i).germRep) (a i)

/-- The maps are injective on the components and have pairwise
disjoint images. Compactness allows restriction to embeddings of
open neighborhoods, see `SourceGermInjective`. -/
structure Embedded (a : BoundaryMaps sliceFunctor B X) : Prop where
  inj : ∀ i, Function.Injective (point (X := (boundaryComponents sliceFunctor B i).germRep) (Y := X) (a i))
  disjoint : Pairwise fun i j =>
    Disjoint (spatialImage (X := X) (S := (boundaryComponents sliceFunctor B i).germRep) (a i))
      (spatialImage (X := X) (S := (boundaryComponents sliceFunctor B j).germRep) (a j))

/-- The maps identify B with the entire boundary, with the arrow
of time pointing out of the region. Thus X represents ∅ ⟶ B. -/
structure OutgoingBoundary (a : BoundaryMaps sliceFunctor B X) : Prop where
  compact : IsCompact X.carrier
  embedded : Embedded a
  sides : ∀ i, OmitsSide (X := X) (S := (boundaryComponents sliceFunctor B i).germRep) (a i)
    (boundaryComponents sliceFunctor B i).sides.future
  boundary : frontier X.carrier = boundaryImage a

/-- The two families of maps present X as an 𝓧-bordism B ⟶ D.
They embed disjointly, cover ∂X and respect the arrows of time. -/
structure BoundaryIdentifications (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    Prop where
  compact : IsCompact X.carrier
  incomingEmbedded : Embedded a
  outgoingEmbedded : Embedded b
  incoming : ∀ i, OmitsSide (X := X) (S := (boundaryComponents sliceFunctor B i).germRep) (a i)
    (boundaryComponents sliceFunctor B i).sides.past
  outgoing : ∀ j, OmitsSide (X := X) (S := (boundaryComponents sliceFunctor D j).germRep) (b j)
    (boundaryComponents sliceFunctor D j).sides.future
  separate : Disjoint (boundaryImage a) (boundaryImage b)
  boundary : frontier X.carrier = boundaryImage a ∪ boundaryImage b

variable {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}

theorem OutgoingBoundary.regular (h : OutgoingBoundary a) : BoundaryModel smoothModel boundaryModel
    X.carrier := by
  intro x hx
  rw [h.boundary] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact (h.sides i).regular (sliceFunctor.obj (B.piece i)).futureModel x hi

theorem BoundaryIdentifications.regular (h : BoundaryIdentifications a b) :
    BoundaryModel smoothModel boundaryModel X.carrier := by
  intro x hx
  rw [h.boundary] at hx
  rcases hx with hi | hi
  · obtain ⟨i,he⟩ := mem_iUnion.mp hi
    exact (h.incoming i).regular (sliceFunctor.obj (B.piece i)).pastModel x he
  · obtain ⟨i,he⟩ := mem_iUnion.mp hi
    exact (h.outgoing i).regular (sliceFunctor.obj (D.piece i)).futureModel x he

theorem boundaryImage_mem (a : BoundaryMaps sliceFunctor B X) (i : B.Index) :
    spatialImage (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (a i) ⊆ boundaryImage a :=
  subset_iUnion (fun i => spatialImage (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (a i)) i

theorem Embedded.post {l : germOf X ⟶ germOf Y} (h : Embedded a)
    (hl : Function.Injective (point l)) : Embedded (sliceFunctor := sliceFunctor) (B := B) (X := Y)
      (ComponentMaps.post (componentGerm) a l) := by
  constructor
  · intro i x y e
    change point (X := (boundaryComponents sliceFunctor B i).germRep) (a i ≫ l) x =
      point (X := (boundaryComponents sliceFunctor B i).germRep) (a i ≫ l) y at e
    rw [point_comp,point_comp] at e
    exact h.inj i (hl e)
  · intro i j hij
    exact disjoint_post hl (h.disjoint hij)

end Bordism

end Wormholes.Source.SmoothStack.GermRep
