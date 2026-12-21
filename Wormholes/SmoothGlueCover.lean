module

public import Wormholes.SmoothGlueBase

/-!
# Sections of a principal covering away from a glued seam

An equivariant map over the gluing is bijective on individual fibers.
Local inverses of the covering projections give continuity of the
pulled back section, without any compactness of the covering spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {M N E H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
    {π : E → M} {ρ : H → N}

namespace FrameMap

variable (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    (f : M → N) (g : E → H) (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z) (hπ : ∀ z, ρ (g z) = f (π z))

include hp hq he in
theorem fiber_injective {u v : E} (h : π u = π v) (h' : g u = g v) : u = v := by
  obtain ⟨r, hr⟩ := hp.apply_eq_iff_mem_orbit.mp h
  change r • v = u at hr
  have hr' : r = 1 := hq.isCancelSMul.right_cancel _ _ (g v) (by
    rw [← he, hr, h', one_smul])
  rw [← hr, hr', one_smul]

include hp hq he hπ in
theorem fiber_surjective (x : M) (y : H) (hy : ρ y = f x) :
    ∃ z : E, π z = x ∧ g z = y := by
  obtain ⟨t, ht⟩ := hp.surjective x
  obtain ⟨r, hr⟩ := hq.apply_eq_iff_mem_orbit.mp (show ρ y = ρ (g t) by rw [hπ, ht, hy])
  exact ⟨r • t, (hp.map_smul r).trans ht, (he r t).trans hr⟩

include hp hq hg he hπ in
/-- The two continuous coordinates in the base and target cover determine
the topology on the source cover locally. -/
theorem continuous_of_projections {Z : Type*} [TopologicalSpace Z] (k : Z → E)
    (hbase : Continuous (π ∘ k)) (hmap : Continuous (g ∘ k)) : Continuous k := by
  rw [continuous_iff_continuousAt]
  intro x
  let L := hp.isCoveringMap.isLocalHomeomorph
  let U := L.localInverseAt (k x)
  have hs : π (k x) ∈ U.source := L.apply_self_mem_localInverseAt_source
  have hc : ContinuousAt (U ∘ (π ∘ k)) x :=
    (U.continuousAt hs).comp (f := π ∘ k) hbase.continuousAt
  have hc' : ContinuousAt (g ∘ U ∘ (π ∘ k)) x := hg.continuousAt.comp hc
  let J := hq.isCoveringMap.isLocalHomeomorph
  let V := J.localInverseAt (g (k x))
  have ht : g (k x) ∈ V.target := J.self_mem_localInverseAt_target
  have ht' : g (U (π (k x))) ∈ V.target := by
    rw [show U (π (k x)) = k x from L.localInverseAt_apply_self]
    exact ht
  apply hc.congr
  filter_upwards [hbase.continuousAt.preimage_mem_nhds (U.open_source.mem_nhds hs),
    hc'.preimage_mem_nhds (V.open_target.mem_nhds ht'),
    hmap.continuousAt.preimage_mem_nhds (V.open_target.mem_nhds ht)] with z hz hu hv
  have hz' : π (U (π (k z))) = π (k z) := L.apply_localInverseAt_of_mem hz
  apply fiber_injective hp hq g he hz'
  apply J.injOn_localInverseAt_target hu hv
  change ρ (g (U (π (k z)))) = ρ (g (k z))
  rw [hπ, hπ, hz']

include hp hq hg he hπ in
theorem section_preimage (hf : Continuous f) (S : Set M) (hs : HasSection ρ (f '' S)) :
    HasSection π S := by
  obtain ⟨s, hs⟩ := hs
  let w := s ∘ imageFactorization f S
  have hw : Continuous w := s.continuous.comp
    ((hf.comp continuous_subtype_val).subtype_mk _)
  choose t ht ht' using fun x : S =>
    fiber_surjective hp hq f g he hπ x.val (w x) (hs (imageFactorization f S x))
  refine ⟨⟨t, continuous_of_projections hp hq f g hg he hπ t ?_ ?_⟩, ht⟩
  · rw [show π ∘ t = Subtype.val from funext ht]
    exact continuous_subtype_val
  · rw [show g ∘ t = w from funext ht']
    exact hw

include hp hq hg he hπ in
theorem section_image_iff [T2Space N] (hf : Continuous f) (S : Set M)
    (hc : IsCompact S) (hi : InjOn f S) :
    HasSection π S ↔ HasSection ρ (f '' S) := by
  refine ⟨?_, section_preimage hp hq f g hg he hπ hf S⟩
  rintro ⟨s, hs⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let e : S ≃ (f '' S) := Equiv.ofBijective (imageFactorization f S)
    ⟨fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)),
      imageFactorization_surjective⟩
  have ce : Continuous e := (hf.comp continuous_subtype_val).subtype_mk _
  let u := ce.homeoOfEquivCompactToT2
  refine ⟨⟨g ∘ s ∘ u.symm, hg.comp (s.continuous.comp u.symm.continuous)⟩, fun y => ?_⟩
  change ρ (g (s (u.symm y))) = y.val
  rw [hπ, hs]
  exact congrArg Subtype.val (u.apply_symm_apply y)

end FrameMap

namespace Glue

variable {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)

/-- The two points identified by the gluing lie outside every closed component. -/
theorem injOn_closedPart (c : ClosedPart B) : InjOn gluing.quotientMap c.points := by
  intro x hx y _ he
  rcases (gluing.fiber x y).mp he with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h
  · exact (Set.disjoint_left.mp c.property hx a.property).elim
  · exact (Set.disjoint_left.mp c.property hx b.property).elim

theorem section_image_iff [CompactSpace M] [T2Space N]
    (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    (g : E → H) (hg : Continuous g) (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, ρ (g z) = gluing.quotientMap (π z)) (c : ClosedPart B) :
    HasSection π c.points ↔ HasSection ρ (gluing.quotientMap '' c.points) := by
  refine FrameMap.section_image_iff hp hq gluing.quotientMap g hg he hπ gluing.cont c.points ?_
    (gluing.injOn_closedPart c)
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c.val
  rw [ClosedPart.points, ← hx, part_mk]
  exact isClosed_connectedComponent.isCompact

end Glue
end Wormholes.SmoothOne
