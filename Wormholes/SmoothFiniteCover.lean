module

public import Mathlib

/-!
# Finite free quotient coverings

The finite-group criterion uses Hausdorff separation rather than local compactness.
The compactness and separation consequences are stated independently.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Topology Set Filter

theorem finite_quotient_cover {G H N : Type*} [Group G] [Finite G]
    [TopologicalSpace H] [TopologicalSpace N] [MulAction G H]
    [ContinuousConstSMul G H] [T2Space H] {ρ : H → N}
    (hq : IsQuotientMap ρ)
    (horbit : ∀ x y, ρ x = ρ y ↔ ∃ g : G, g • y = x)
    (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) :
    IsQuotientCoveringMap ρ G where
  __ := hq
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := horbit _ _
  disjoint x := by
    let I := {g : G // g ≠ 1}
    have hne : ∀ g : I, g.val • x ≠ x := fun g h => g.property (hfree g x h)
    choose U V hU hV hd using fun g : I => t2_separation_nhds (hne g)
    let W : Set H := ⋂ g : I, (g.val • ·) ⁻¹' U g ∩ V g
    have hW : W ∈ 𝓝 x := iInter_mem.mpr fun g =>
      inter_mem ((continuous_const_smul g.val).continuousAt (hU g)) (hV g)
    refine ⟨W, hW, ?_⟩
    intro g hg
    by_contra hgne
    let j : I := ⟨g, hgne⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
    exact (hd j).le_bot ⟨(mem_iInter.mp hz j).1, (mem_iInter.mp hgz j).2⟩

theorem finite_quotient_cover_of_compact {G H N : Type*} [Group G] [Finite G]
    [TopologicalSpace H] [TopologicalSpace N] [MulAction G H]
    [ContinuousConstSMul G H] [T2Space H] [CompactSpace H] [T2Space N]
    {ρ : H → N} (hcont : Continuous ρ) (hsurj : Function.Surjective ρ)
    (horbit : ∀ x y, ρ x = ρ y ↔ ∃ g : G, g • y = x)
    (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) :
    IsQuotientCoveringMap ρ G :=
  finite_quotient_cover (IsQuotientMap.of_surjective_continuous hsurj hcont) horbit hfree

theorem quotientCover_t2 {G E M : Type*} [Group G] [MulAction G E]
    [TopologicalSpace E] [TopologicalSpace M] [T2Space M] {π : E → M}
    (hp : IsQuotientCoveringMap π G) : T2Space E := by
  let := hp.toContinuousConstSMul
  apply t2Space_iff_nhds.mpr
  intro x y hxy
  by_cases he : π x = π y
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
    obtain ⟨U, hU, hd⟩ := hp.disjoint y
    refine ⟨(g • ·) '' U, (isOpenMap_smul g).image_mem_nhds hU, U, hU, ?_⟩
    apply Set.disjoint_iff.mpr
    intro z hz
    have hg := hd g ⟨z, hz⟩
    exact hxy (by simp [hg])
  · obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds he
    exact ⟨π ⁻¹' U, hp.continuous.continuousAt hU, π ⁻¹' V,
      hp.continuous.continuousAt hV, hd.preimage π⟩

theorem quotientCover_closed {G E M : Type*} [Group G] [Finite G] [MulAction G E]
    [TopologicalSpace E] [TopologicalSpace M] {π : E → M}
    (hp : IsQuotientCoveringMap π G) : IsClosedMap π := by
  let := hp.toContinuousConstSMul
  intro C hC
  apply hp.toIsQuotientMap.isClosed_preimage.mp
  have heq : π ⁻¹' (π '' C) = ⋃ g : G, (g • ·) '' C := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hxy.symm
      exact mem_iUnion.mpr ⟨g, y, hy, hg⟩
    · intro hx
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, (hp.map_smul g).symm⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun g => isClosedMap_smul g C hC

theorem quotientCover_proper {G E M : Type*} [Group G] [Finite G] [MulAction G E]
    [TopologicalSpace E] [TopologicalSpace M] {π : E → M}
    (hp : IsQuotientCoveringMap π G) : IsProperMap π := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hp.continuous, quotientCover_closed hp, ?_⟩
  intro m
  obtain ⟨e, he⟩ := hp.surjective m
  let e' : π ⁻¹' {m} := ⟨e, he⟩
  let : Finite (π ⁻¹' {m}) := Finite.of_equiv G (hp.fiberEquivGroup e').symm
  exact Set.toFinite _ |>.isCompact

theorem quotientCover_compact {G E M : Type*} [Group G] [Finite G] [MulAction G E]
    [TopologicalSpace E] [TopologicalSpace M] [CompactSpace M] {π : E → M}
    (hp : IsQuotientCoveringMap π G) : CompactSpace E := by
  exact ⟨by simpa using (quotientCover_proper hp).isCompact_preimage isCompact_univ⟩

theorem t2Space_quotient_of_closed {E : Type*} [TopologicalSpace E]
    [CompactSpace E] [T2Space E] (r : Setoid E)
    (h : IsClosed {z : E × E | r z.1 z.2}) : T2Space (Quotient r) := by
  let q : E → Quotient r := Quotient.mk r
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hclosed : IsClosedMap q := by
    intro C hC
    apply hq.isClosed_preimage.mp
    have heq : q ⁻¹' (q '' C) =
        Prod.snd '' ({z : E × E | r z.1 z.2} ∩ (C ×ˢ Set.univ)) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨(y, x), ⟨Quotient.exact hxy, hy, mem_univ x⟩, rfl⟩
      · rintro ⟨⟨y, z⟩, ⟨hyz, hy, _⟩, rfl⟩
        exact ⟨y, hy, Quotient.sound hyz⟩
    rw [heq]
    exact ((h.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  have hproper : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hq.continuous, hclosed, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    have heq : q ⁻¹' {q x} = {z | r z x} := by
      ext z
      exact Quotient.eq
    rw [heq]
    exact (h.preimage (continuous_id.prodMk continuous_const)).isCompact
  have hprod := hproper.prodMap hproper
  have hprodq := hprod.isClosedMap.isQuotientMap hprod.continuous
    (hq.surjective.prodMap hq.surjective)
  apply t2_iff_isClosed_diagonal.mpr
  apply hprodq.isClosed_preimage.mp
  convert h using 1
  ext z
  exact Quotient.eq

end Wormholes.SmoothOne
