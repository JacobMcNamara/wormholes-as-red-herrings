module

public import Wormholes.SourceGermRepresentative
public import Wormholes.SourceGermRemainingBoundary

/-!
# Transport of boundary identifications along an 𝓧-isomorphism

An 𝓧-isomorphism of the germs along the two regions transports
their boundary identifications. Compactness, the boundary and the
conditions on past and future sides are all preserved.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial Wormholes.Spatial.Germ Outward

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {forgetArrow : ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

theorem OutgoingBoundary.transport {a : BoundaryMaps sliceFunctor B X} (h : OutgoingBoundary a)
    (e : germOf X ≅ germOf Y) :
    OutgoingBoundary (along a e.hom) := by
  let _ := isCompact_iff_compactSpace.mp h.compact
  have hy : IsCompact Y.carrier := isCompact_iff_compactSpace.mpr (homeomorph e).compactSpace
  refine ⟨hy,h.embedded.post (homeomorph e).injective,?_,?_⟩
  · intro i
    let j : germOf (onSet Y.ambient ∅) ⟶ germOf Y := sub Y.ambient (empty_subset Y.carrier)
    apply (h.sides i).post (j := j) h.compact isCompact_empty (homeomorph e).injective
      (fun y => Or.inl ((homeomorph e).surjective y))
    apply disjoint_left.mpr
    rintro _ _ ⟨z,_⟩
    exact z.property.elim
  · have hf (x : X.carrier) :
        (point e.hom x).val ∈ frontier Y.carrier ↔ x.val ∈ boundaryImage a := by
      rw [← h.boundary, mem_frontier_iff_notMem_interior (point e.hom x).property,
        mem_frontier_iff_notMem_interior x.property,interior_iff_of_iso]
    ext z
    rw [boundaryImage_along]
    constructor
    · intro hz
      have hzy : z ∈ Y.carrier := hy.isClosed.frontier_subset hz
      obtain ⟨x,he⟩ := (homeomorph e).surjective ⟨z,hzy⟩
      have ex : (point e.hom x).val = z := congrArg Subtype.val he
      exact ⟨x,(hf x).mp (ex.symm ▸ hz),ex⟩
    · rintro ⟨x,hx,rfl⟩
      exact (hf x).mpr hx

theorem outgoing_of_representsOutgoing {a : BoundaryMaps sliceFunctor B X}
    {f : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B}
    (h : (outgoingRegions sliceFunctor).realization.RepresentsOutgoing f (M := germOf X) a) :
      OutgoingBoundary a := by
  obtain ⟨m,u,e,_,ha⟩ := h
  have ho := (m.index.boundaryIdentifications.relabel u).transport (Y := X) e
  exact (show along (sliceFunctor := sliceFunctor) (B := B) (X := m.index.region) (T := X)
    (ComponentMaps.pull (componentGerm) u m.index.boundaryMaps) e.hom = a from ha) ▸ ho

theorem boundaryIdentifications_of_represents (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
    {f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData B D}
    (h : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f (M :=
      germOf X) a b) :
    BoundaryIdentifications a b :=
  (outgoing_iff o).mp (outgoing_of_representsOutgoing (f := f) h)

end Wormholes.Source.SmoothStack.GermRep.Bordism
