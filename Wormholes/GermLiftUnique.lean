module

public import Wormholes.GermSpatialSlice
public import Mathlib.Topology.Covering.Basic

/-!
# Uniqueness of lifts of ambient germs along a slice

Two projected germs may agree without the projection itself defining an
arrow of the germ groupoid. When the projection is locally injective, agreement
of the lifts along the slice then implies agreement in ambient neighborhoods.
-/

public section

namespace Wormholes.Spatial.Germ.Arrow

open Filter
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}

/-- The projections of two germs agree near every point of the specified subset. -/
def OverEq (f g : Arrow S T) (p : Y → Z) : Prop :=
  ∃ F otherMap : Map S T, mk F = f ∧ mk otherMap = g ∧ ∀ x ∈ S, (p ∘ F.partialHomeomorph) =ᶠ[𝓝 x] (p ∘ otherMap.partialHomeomorph)

/-- Any pair of representatives can be used to test projected equality. -/
theorem mk_overEq_iff (F otherMap : Map S T) (p : Y → Z) :
    (mk F).OverEq (mk otherMap) p ↔ ∀ x ∈ S, (p ∘ F.partialHomeomorph) =ᶠ[𝓝 x] (p ∘ otherMap.partialHomeomorph) := by
  constructor
  · rintro ⟨F', G', hF, hG, h⟩ x hx
    filter_upwards [mk_eq.mp hF x hx, mk_eq.mp hG x hx, h x hx] with y hy hy' he
    exact (congrArg p hy.symm).trans (he.trans (congrArg p hy'))
  · exact fun h => ⟨F, otherMap, rfl, rfl, h⟩

theorem eq_of_locallyInjective (p : Y → Z) (hp : IsLocallyInjective p) {f g : Arrow S T}
    (h : f.OverEq g p) (hw : f.onSlice = g.onSlice) : f = g := by
  obtain ⟨F, otherMap, rfl, rfl, hFG⟩ := h
  apply mk_eq.mpr
  intro x hx
  have he : F.partialHomeomorph x = otherMap.partialHomeomorph x :=
    congrArg (fun e : S ≃ₜ T => (e ⟨x, hx⟩).val) hw
  obtain ⟨U, ho, hU, hinj⟩ := hp (F.partialHomeomorph x)
  have hU' : otherMap.partialHomeomorph x ∈ U := he ▸ hU
  filter_upwards [(F.partialHomeomorph.continuousAt (F.source hx)).tendsto.eventually (ho.eventually_mem hU),
    (otherMap.partialHomeomorph.continuousAt (otherMap.source hx)).tendsto.eventually (ho.eventually_mem hU'),
    hFG x hx] with y hy hy' hpy
  exact hinj hy hy' hpy

variable [TopologicalSpace Z]

theorem eq_of_covering (p : Y → Z) (hp : IsCoveringMap p) {f g : Arrow S T}
    (h : f.OverEq g p) (hw : f.onSlice = g.onSlice) : f = g :=
  eq_of_locallyInjective p hp.isLocalHomeomorph.isLocallyInjective h hw

theorem onSlice_eq_iff_of_covering (p : Y → Z) (hp : IsCoveringMap p) {f g : Arrow S T}
    (h : f.OverEq g p) : f.onSlice = g.onSlice ↔ f = g :=
  ⟨eq_of_covering p hp h, congrArg onSlice⟩

end Wormholes.Spatial.Germ.Arrow
