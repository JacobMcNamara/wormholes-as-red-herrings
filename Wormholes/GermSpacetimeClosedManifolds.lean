module

public import Wormholes.GermSpacetimeCompact
public import Wormholes.GermSpacetimeClopen
public import Wormholes.SpatialClosedRepresentatives

/-!
# Global 𝓧-structures representing closed bordisms

A compact region with empty frontier is open and closed in its
ambient spacetime. It is thus a closed manifold, with a global
𝓧-structure obtained by restriction. This gives representatives
of all the bordisms ∅ → ∅.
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
open SectionGerm Outward
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks :
  Pullbacks (rule smoothModel) sheaves)
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion pullbacks.action}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).region.carrier)


theorem whole_model (P : StructuredRegion pullbacks.action) (h : frontier P.region.carrier = ∅) :
    ∃ X : Compact smoothModel, ∃ x : Global sheaves X, Nonempty (whole pullbacks X x ≅ P) := by
  obtain ⟨Z,hz,⟨e⟩⟩ := clopen_model P.region (isClopen_iff_frontier_eq_empty.mpr h).isOpen
  obtain ⟨x,hx⟩ := (Pullbacks.along_univ_bijective sheaves Z).2 (pullbacks.action.pull e.hom P.xStructure)
  exact ⟨⟨Z,hz⟩,x,⟨StructuredRegion.iso e hx.symm⟩⟩

theorem closed_frontier (Y : (outgoingRegions.{u,v,h,w,z} boundaryModel σ).Item)
    (p : closedBoundary hermitianData ⟶ (outgoingRegions boundaryModel σ).restriction.obj Y) :
    frontier Y.index.region.region.carrier = ∅ := by
  rw [Y.index.boundaryIdentifications.boundary]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j|j,_⟩ := p.indexEquiv.surjective i <;> exact PEmpty.elim j

def closedRepresentatives : Realization.ClosedRepresentatives (outgoingRegions.{u,v,h,w,z} boundaryModel
    σ).restriction hermitianData (Global sheaves) where
  region X x := (outgoingRegions boundaryModel σ).item (closedRegion pullbacks hermitianData boundaryModel σ X x)
  boundaryIso _ _ := 𝟙 _
  covers := by
    intro Y p
    obtain ⟨X,x,⟨e⟩⟩ := whole_model pullbacks Y.index.region (closed_frontier pullbacks hermitianData
      boundaryModel σ Y p)
    refine ⟨X,x,⟨⟨e,p,?_⟩⟩⟩
    exact emptyBoundaryMaps_eq pullbacks hermitianData _ _

end Wormholes.Spatial.Germ.Spacetime
