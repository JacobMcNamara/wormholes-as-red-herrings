module

public import Wormholes.GermSpacetimeGluingComponents
public import Wormholes.GermSpacetimeOutward
public import Wormholes.SpatialGluing

/-!
# Closure under gluing along the common boundary

Choose representatives of the two bordisms with their boundary
identifications. Gluing gives a compact region with 𝓧-structure.
The remaining maps identify its incoming and outgoing boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B C : Boundary.{z} N} {U V W : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}


variable (o : RespectsArrowOfTime forgetArrow σ)

include o in
theorem represents_of_identifiesBoundary (h : IdentifiesBoundary boundaryModel σ a b) :
    ∃ f : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData A B,
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow f a b :=
  ((outgoing_iff o).mpr h).represents

include o in
theorem exists_boundaryIdentifications (f : BordismIsoClass (outgoingRegions boundaryModel σ).restriction
    hermitianData A B) :
    ∃ (P : StructuredRegion action) (a : ComponentMaps Φ A P) (b : ComponentMaps Φ B P),
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow f a b ∧
        IdentifiesBoundary boundaryModel σ a b := by
  obtain ⟨m,c,rfl⟩ := presentation f
  let x := pull Φ c ((outgoingRegions boundaryModel σ).realization.boundaryMaps m)
  have hx : Outgoing boundaryModel σ x := Outgoing.relabel o m.index.boundaryIdentifications c
  refine ⟨_,forgetArrow.outgoing (A := A) (ComponentMaps.right Φ x),ComponentMaps.left Φ x,?_,?_⟩
  · unfold Realization.Represents
    rw [forgetArrow.in_out,join_split]
    exact (outgoingRegions boundaryModel σ).realization.representsOutgoing_present m c
  · apply (outgoing_iff o).mp
    rw [forgetArrow.in_out,join_split]
    exact hx

include o in
theorem closed_under_gluing [LocallyCompactSpace ModelSpace] (boundaryModel : Set ModelSpace) :
    (outgoingRegions.{u,v,h,w,z} boundaryModel σ).realization.ClosedUnderGluing forgetArrow := by
  intro A B C g f
  obtain ⟨U,a,b,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨V,c,d,hg,k⟩ := exists_boundaryIdentifications o g
  obtain ⟨m,hm⟩ := h.exists_gluing k
  obtain ⟨z,hz⟩ := represents_of_identifiesBoundary o hm
  exact ⟨z,U,V,a,b,c,d,m,hf,hg,hz⟩

end Wormholes.Spatial.Germ.Spacetime
