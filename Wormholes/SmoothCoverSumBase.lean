module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Algebra.Group.Action.Sum

/-! # Disjoint unions of principal covering maps

The action on the total-space sum is Mathlib's existing `Sum` action.
No new action or topological-action instances are declared here.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {G E E' M M' : Type*} [Group G]
  [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace M] [TopologicalSpace M']
  [MulAction G E] [MulAction G E'] {π : E → M} {π' : E' → M'}

/-- The disjoint union of two principal coverings for the same group is
a principal covering under the componentwise sum action. -/
theorem cover_sum (hp : IsQuotientCoveringMap π G)
    (hp' : IsQuotientCoveringMap π' G) :
    IsQuotientCoveringMap (Sum.map π π') G where
  toIsQuotientMap :=
    (hp.isCoveringMap.isOpenMap.sumMap hp'.isCoveringMap.isOpenMap).isQuotientMap
      (hp.continuous.sumMap hp'.continuous) (by
        rintro (x | x)
        · obtain ⟨e, rfl⟩ := hp.toIsQuotientMap.surjective x
          exact ⟨Sum.inl e, rfl⟩
        · obtain ⟨e, rfl⟩ := hp'.toIsQuotientMap.surjective x
          exact ⟨Sum.inr e, rfl⟩)
  continuous_const_smul g :=
    (hp.continuous_const_smul g).sumMap (hp'.continuous_const_smul g)
  apply_eq_iff_mem_orbit := by
    rintro (x | x) (y | y)
    · simpa only [Sum.map_inl, Sum.inl.injEq, MulAction.mem_orbit_iff,
        Sum.smul_inl] using hp.apply_eq_iff_mem_orbit (e₁ := x) (e₂ := y)
    · simp only [Sum.map_inl, Sum.map_inr, Sum.inl_ne_inr, MulAction.mem_orbit_iff,
        Sum.smul_inr, Sum.inr_ne_inl, exists_false]
    · simp only [Sum.map_inl, Sum.map_inr, Sum.inr_ne_inl, MulAction.mem_orbit_iff,
        Sum.smul_inl, Sum.inl_ne_inr, exists_false]
    · simpa only [Sum.map_inr, Sum.inr.injEq, MulAction.mem_orbit_iff,
        Sum.smul_inr] using hp'.apply_eq_iff_mem_orbit (e₁ := x) (e₂ := y)
  disjoint := by
    rintro (x | x)
    · obtain ⟨U, hU, hdisj⟩ := hp.disjoint x
      refine ⟨Sum.inl '' U, isOpenMap_inl.image_mem_nhds hU, fun g hg => ?_⟩
      rcases hg with ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ⟨z, hz, he⟩⟩
      apply hdisj g
      refine ⟨g • y, ⟨y, hy, rfl⟩, ?_⟩
      have he' : z = g • y := Sum.inl.inj he
      exact he' ▸ hz
    · obtain ⟨U, hU, hdisj⟩ := hp'.disjoint x
      refine ⟨Sum.inr '' U, isOpenMap_inr.image_mem_nhds hU, fun g hg => ?_⟩
      rcases hg with ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ⟨z, hz, he⟩⟩
      apply hdisj g
      refine ⟨g • y, ⟨y, hy, rfl⟩, ?_⟩
      have he' : z = g • y := Sum.inr.inj he
      exact he' ▸ hz

end Wormholes.SmoothOne
