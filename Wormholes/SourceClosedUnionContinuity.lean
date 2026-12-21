module

public import Wormholes.SourceClosedRegions
public import Wormholes.SourceGluingFixedBoundary
public import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of disjoint union from ordinary gluing

An empty boundary recovers the closed 𝓧-manifolds. When this
identification respects the chosen topology for one empty boundary,
joint continuity of disjoint union follows by gluing there. No product
of quotient maps is assumed to be a quotient map.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.GluingTopology

open GeometricAmplitude RegionWithBoundaryMap
open scoped Topology

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {structureTopology : sources.XStructureTopology} (L : GluingTopology structureTopology)

/-- The topology on closed regions agrees with the original topology
on closed bordisms for at least one choice of empty subset. -/
def CompatibleEmpty : Prop :=
  letI := structureTopology.onStructures
  letI := finalTopology sources.classOf
  ∃ (S : sources.GermRep) (hS : S.carrier = ∅),
    L.onRegions S = TopologicalSpace.induced (emptyEquiv S hS) inferInstance

/-- Continuity in the direction that adds the empty boundary identification suffices. -/
theorem continuousMul_of_withEmptyBoundary {S : sources.GermRep} (hS : S.carrier = ∅) :
    letI := L.onRegions
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    Continuous (withEmptyBoundary S hS) → ContinuousMul sources.ClosedIsoClass := by
  let _ := L.onRegions
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  intro hc
  have hk : IsCompact S.carrier := hS.symm ▸ isCompact_empty
  exact ⟨L.glue_family hk _ _ _ (hc.comp continuous_fst) (hc.comp continuous_snd)
    (fun p => glues_mul S hS p.1 p.2)⟩

theorem continuousMul (h : L.CompatibleEmpty) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousMul sources.ClosedIsoClass := by
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  obtain ⟨S,hS,he⟩ := h
  apply L.continuousMul_of_withEmptyBoundary hS
  change Continuous[inferInstance, L.onRegions S] ((emptyEquiv S hS).symm)
  rw [he, continuous_induced_rng]
  simpa only [Equiv.self_comp_symm] using (continuous_id : Continuous (id : sources.ClosedIsoClass → _))

end Wormholes.Source.SmoothStack.GermRep.GluingTopology
