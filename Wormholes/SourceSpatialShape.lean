module

public import Wormholes.SourceGermSlice
public import Wormholes.GermFacing
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Compact spatial hypersurfaces have finitely many components

The two sides identify the slice locally with the frontier of a
half-space. No connectedness hypothesis is needed to recover the
finite family presentation used in the construction.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open Filter Set Wormholes.Spatial.Germ
open scoped Topology Manifold

/-- The standard local boundary model. A zero-dimensional manifold
has no nonempty hypersurface. -/
def halfSpace : (d : ℕ) → Set (EuclideanSpace ℝ (Fin d))
  | 0 => ∅
  | _+1 => {x | 0 ≤ x 0}

theorem halfSpace_range (d : ℕ) [NeZero d] :
    halfSpace d = Set.range (𝓡∂ d) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => exact (range_euclideanHalfSpace (d+1)).symm

theorem convex_frontier_halfSpace (d : ℕ) : Convex ℝ (frontier (halfSpace d)) := by
  cases d with
  | zero => rw [halfSpace,frontier_empty]; exact fun _ h => h.elim
  | succ n =>
    rw [halfSpace_range,frontier_range_modelWithCornersEuclideanHalfSpace]
    intro x hx y hy a b _ _ _
    change 0 = x 0 at hx
    change 0 = y 0 at hy
    change 0 = a * (x 0) + b * (y 0)
    rw [← hx,← hy,mul_zero,mul_zero,add_zero]

section

variable {X : Type*} [TopologicalSpace X] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [ChartedSpace H X] {S : Set X} {D : Set H}

private theorem frontier_congr {L R : Set X} {x : X}
    (h : ∀ᶠ y in 𝓝 x, y ∈ L ↔ y ∈ R) :
    x ∈ frontier L ↔ x ∈ frontier R := by
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure,
    mem_inter_iff,mem_inter_iff,mem_closure_iff_frequently,mem_closure_iff_frequently,
    mem_closure_iff_frequently,mem_closure_iff_frequently]
  exact and_congr (not_congr (eventually_congr (h.mono fun _ e => not_congr e)))
    (not_congr (eventually_congr (h.mono fun _ e => not_congr (not_congr e))))

theorem side_chart (s : Sides S) {x : X} (hx : x ∈ S)
    (m : BoundaryModelAt (𝓘(ℝ,H)) D s.futureᶜ x) :
    ∃ e : OpenPartialHomeomorph X H, x ∈ e.source ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ e y ∈ frontier D := by
  obtain ⟨e,hx',_,_,he⟩ := m
  have o : s.Outgoing s.futureᶜ := Eventually.of_forall fun _ => Iff.rfl
  refine ⟨e,hx',?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.mp o.frontier_iff x hx,
    e.open_source.mem_nhds hx',he.eventually_nhds] with y hs hy hm
  have h := Set.ext_iff.mp (e.preimage_frontier D) y
  simp only [mem_inter_iff,hy,true_and,mem_preimage] at h
  exact (hs.symm.trans (frontier_congr (R := e ⁻¹' D) hm)).trans h.symm

/-- The given atlas on the ambient manifold and half-space charts suffice. -/
theorem locallyConnected_side (s : Sides S) (c : Convex ℝ (frontier D))
    (m : ∀ x ∈ S, BoundaryModelAt (𝓘(ℝ,H)) D s.futureᶜ x) :
    LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hu
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hu
  obtain ⟨V,hv,hvu⟩ := mem_comap.mp hu
  obtain ⟨e,he,h⟩ := side_chart s x.property (m x.val x.property)
  have hw : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ V ∧ (e.symm z ∈ S ↔ z ∈ frontier D) := by
    rw [← e.map_nhds_eq he, Filter.eventually_map]
    filter_upwards [e.open_source.mem_nhds he,hv,h] with y hy hY ha
    exact ⟨e.map_source hy,(e.left_inv hy).symm ▸ hY,by rw [e.left_inv hy]; exact ha⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hw
  let W := Metric.ball (e x) r ∩ frontier D
  let g : W → S := fun z => ⟨e.symm z.val,(hb z.property.1).2.2.mpr z.property.2⟩
  have hc : Continuous g := by
    have l : W ⊆ e.target := fun z hz => (hb hz.1).1
    exact (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono l)).subtype_mk _
  let _ : PreconnectedSpace W :=
    isPreconnected_iff_preconnectedSpace.mp ((convex_ball _ _).inter c).isPreconnected
  refine ⟨range g,?_,isPreconnected_range hc,?_⟩
  · have hf := (e.continuousAt he).tendsto.eventually (Metric.ball_mem_nhds (e x) hr)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he),continuous_subtype_val.continuousAt.tendsto.eventually hf,
      continuous_subtype_val.continuousAt.tendsto.eventually h] with y hy hy' hz
    exact ⟨⟨e y,hy',hz.mp y.property⟩,Subtype.ext (e.left_inv hy)⟩
  · rintro _ ⟨z,rfl⟩
    exact hvu (show (g z).val ∈ V from (hb z.property.1).2.1)

end
end Wormholes.Source
