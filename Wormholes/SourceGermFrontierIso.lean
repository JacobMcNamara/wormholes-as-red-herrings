module

public import Wormholes.SourceGermImage
public import Wormholes.SourceGermFamily
public import Wormholes.SourceGermBoundaryMapsIso

/-!
# The germ of spacetime along the whole boundary

A family of outgoing boundary identifications gives a single
𝓧-isomorphism from the disjoint union of the boundary germs to
the germ along ∂X. This isomorphism is determined by its composite
with the inclusion into X. It takes the future side to the exterior.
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
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}

abbrev boundaryGermRep (X : sources.GermRep) : sources.GermRep :=
  onSet X.ambient (frontier X.carrier)

abbrev inclusion (h : IsCompact X.carrier) : germOf (boundaryGermRep X) ⟶ germOf X :=
  sub X.ambient h.isClosed.frontier_subset

variable {a : BoundaryMaps sliceFunctor B X}

theorem OutgoingBoundary.boundary_iso (h : OutgoingBoundary a) (boundaryUnion :
    BoundaryUnion (boundaryComponents sliceFunctor B)) :
    ∃! e : germOf boundaryUnion.apex.germRep ≅ germOf (boundaryGermRep X),
      (∀ i, boundaryUnion.leg i ≫ e.hom ≫ inclusion h.compact = a i) ∧
      CarriesSide e.hom boundaryUnion.apex.sides.future X.carrierᶜ := by
  have hd : spatialImage (boundaryUnion.desc a) = frontier X.carrier :=
    (boundaryUnion.image_desc a).trans h.boundary.symm
  obtain ⟨e,he,hu⟩ := image_iso (M := X.ambient) (boundaryUnion.desc a)
    h.compact.isClosed.frontier_subset boundaryUnion.apex.compact
    (boundaryUnion.injective_desc a h.embedded.inj h.embedded.disjoint) hd
  change e.hom ≫ inclusion h.compact = boundaryUnion.desc a at he
  refine ⟨e,⟨fun i => by rw [he,boundaryUnion.leg_desc],?_⟩,?_⟩
  · have hs : CarriesSide (inclusion h.compact) X.carrier X.carrier := by
      exact ⟨_,𝟙 _,(shrink sources).id_mem _,enlarge X.ambient h.compact.isClosed.frontier_subset,
        by rw [(germFunctor).map_id,Category.id_comp]; rfl,fun _ => Iff.rfl⟩
    have hh : CarriesSide e.hom boundaryUnion.apex.sides.futureᶜ X.carrier := by
      apply hs.cancel_right
      rw [he]
      exact boundaryUnion.future_desc a h.sides
    simpa only [compl_compl] using hh.compl
  · intro d h'
    apply hu
    exact boundaryUnion.ext fun i => (h'.1 i).trans (boundaryUnion.leg_desc a i).symm

theorem OutgoingBoundary.detects (h : OutgoingBoundary a) (boundaryUnion : BoundaryUnion (boundaryComponents
    sliceFunctor B))
    {Z : (shrink sources).Localization} {f g : Z ⟶ germOf boundaryUnion.apex.germRep}
    (e : f ≫ boundaryUnion.desc a = g ≫ boundaryUnion.desc a) : f = g := by
  obtain ⟨u,⟨hu,_⟩,_⟩ := h.boundary_iso boundaryUnion
  have he : u.hom ≫ inclusion h.compact = boundaryUnion.desc a :=
    boundaryUnion.ext fun i => (hu i).trans (boundaryUnion.leg_desc a i).symm
  let _ : Mono (inclusion h.compact) := sub_mono _
  exact (cancel_mono (u.hom ≫ inclusion h.compact)).mp (by rw [he]; exact e)

theorem boundaryIdentifications_iff {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
    (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {b : BoundaryMaps sliceFunctor D X} :
    BoundaryIdentifications a b ↔ ∃ f : BordismIsoClass (outgoingRegions sliceFunctor).restriction
      hermitianData B D,
      (outgoingRegions sliceFunctor).realization.Represents forgetArrow f a b :=
  ⟨exists_bordism o,fun ⟨_,hf⟩ => boundaryIdentifications_of_represents o hf⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep
