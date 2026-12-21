module

public import Wormholes.GermGlobalSections
public import Wormholes.GermSpacetimeOutgoingRegions
public import Wormholes.SpatialClosedBordisms

/-!
# Closed 𝓧-manifolds as compact regions

For a closed manifold X with 𝓧-structure take the whole of X as
the region. Its frontier is empty, and both families of boundary
identifications are empty.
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


abbrev Compact (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :=
  {X : Spacetime.{u} smoothModel // IsCompact (univ : Set X.space)}

abbrev Global (sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)) (X : Compact smoothModel) :=
  Sections (sheaves X.val) ⊤

def whole (X : Compact smoothModel) (x : Global sheaves X) : StructuredRegion pullbacks.action :=
  pullbacks.block (i := X.val) x X.property

theorem frontier_whole (X : Compact smoothModel) (x : Global sheaves X) :
    frontier (whole pullbacks X x).region.carrier = ∅ :=
  frontier_univ

def emptyBoundaryMaps (P : StructuredRegion pullbacks.action) : ComponentMaps Φ (closedBoundary.{z}
    hermitianData) P := by
  rintro (i|i) <;> exact PEmpty.elim i

theorem emptyBoundaryMaps_eq {P : StructuredRegion pullbacks.action} (a b : ComponentMaps Φ
    (closedBoundary.{z} hermitianData) P) :
    a = b := by
  funext i
  rcases i with i|i <;> exact PEmpty.elim i

theorem boundaryImage_empty {P : StructuredRegion pullbacks.action} (a : ComponentMaps Φ (closedBoundary.{z}
    hermitianData) P) :
    componentImages a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i|i,_⟩ := mem_iUnion.mp hx <;> exact PEmpty.elim i

def closedRegion (X : Compact smoothModel) (x : Global sheaves X) : OutgoingRegion.{u,v,h,w,z} boundaryModel
    σ where
  region := whole pullbacks X x
  boundary := closedBoundary hermitianData
  boundaryMaps := emptyBoundaryMaps pullbacks hermitianData _
  boundaryIdentifications := {
    regular := by
      intro y hy
      rw [frontier_whole] at hy
      exact (notMem_empty _ hy).elim
    embedded := by
      constructor
      · rintro (i|i) <;> exact PEmpty.elim i
      · rintro (i|i) <;> exact PEmpty.elim i
    sides := by rintro (i|i) <;> exact PEmpty.elim i
    boundary := (frontier_whole _ _ _).trans (boundaryImage_empty pullbacks hermitianData _).symm }

end Wormholes.Spatial.Germ.Spacetime
