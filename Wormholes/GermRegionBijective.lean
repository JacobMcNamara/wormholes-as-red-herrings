module

public import Wormholes.GermRegionEtale
public import Wormholes.GermRegionEmpty
public import Wormholes.GermRegionPoints
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Detecting isomorphisms by bijectivity on compact regions

For a germ of a local diffeomorphism with Hausdorff target,
injectivity on the compact region implies injectivity on some
open neighborhood. If the map of regions is bijective, the local
inverses there give an inverse germ.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory Filter Set
open scoped Topology Manifold ContDiff

universe v u

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

section Neighborhood

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ModelSpace M] [ChartedSpace ModelSpace N] {s : Set M} {t : Set N} {f : M → N}

/-- The inverse on a neighborhood where the map is injective
is a local diffeomorphism near each point of the image of the region. -/
theorem inverse_of_bijOn [T2Space N] (hs : IsCompact s) (hne : s.Nonempty)
    (h : BijOn f s t) (hf : ∀ x ∈ s, IsLocalDiffeomorphAt smoothModel smoothModel ∞ f x) :
    ∃ g : N → M, MapsTo g t s ∧
      (∀ y ∈ t, ∀ᶠ z in 𝓝 y, IsLocalDiffeomorphAt smoothModel smoothModel ∞ g z) ∧
      (∀ x ∈ s, g ∘ f =ᶠ[𝓝 x] id) ∧ (∀ y ∈ t, f ∘ g =ᶠ[𝓝 y] id) := by
  have loc : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn f u := by
    intro x hx
    have a := hf x hx
    exact ⟨a.localInverse.target, a.localInverse.open_target.mem_nhds a.localInverse_mem_target,
      (show LeftInvOn a.localInverse f a.localInverse.target from
        fun _ hz => a.localInverse_left_inv hz).injOn⟩
  obtain ⟨U, hU, hsu, hi⟩ := h.injOn.exists_isOpen_superset hs
    (fun x hx => (hf x hx).contMDiffAt.continuousAt) loc
  have _ : Nonempty M := ⟨hne.choose⟩
  let g := Function.invFunOn f U
  have hl : LeftInvOn g f U := hi.leftInvOn_invFunOn
  have right : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, IsLocalDiffeomorphAt smoothModel smoothModel ∞ g z ∧ f (g z) = z := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    have a := hf x hx
    have h₁ : a.localInverse.source ∈ 𝓝 (f x) :=
      a.localInverse.open_source.mem_nhds a.localInverse_mem_source
    have h₂ : a.localInverse ⁻¹' U ∈ 𝓝 (f x) := by
      apply a.continuousAt_localInverse.preimage_mem_nhds
      rw [a.localInverse_left_inv a.localInverse_mem_target]
      exact hU.mem_nhds (hsu hx)
    have he : a.localInverse =ᶠ[𝓝 (f x)] g := by
      filter_upwards [h₁, h₂] with z hz hu
      exact (show g z = a.localInverse z by
        simpa only [a.localInverse_right_inv hz] using hl (show a.localInverse z ∈ U from hu)).symm
    filter_upwards [h₁, he.eventually_nhds] with z hz hez
    refine ⟨Rule.etale_congr (a.localInverse.isLocalDiffeomorphAt smoothModel smoothModel ∞ hz) hez, ?_⟩
    exact (congrArg f hez.self_of_nhds.symm).trans (a.localInverse_right_inv hz)
  refine ⟨g, ?_, fun y hy => (right y hy).mono fun _ hz => hz.1, ?_,
    fun y hy => (right y hy).mono fun _ hz => hz.2⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    rw [hl (hsu hx)]
    exact hx
  · intro x hx
    filter_upwards [hU.mem_nhds (hsu hx)] with z hz
    exact hl hz

end Neighborhood

variable {X : D → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)]
  {A B : Region (Rule.etale smoothModel X)}

/-- A germ of a local diffeomorphism with Hausdorff target is
an isomorphism if it induces a bijection of the compact regions. -/
theorem iso_of_bijective [T2Space (X B.index)] (f : A ⟶ B)
    (h : Function.Bijective (point f)) : IsIso f := by
  rcases A.carrier.eq_empty_or_nonempty with ha | ha
  · have hb : B.carrier = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨x, _⟩ := h.2 ⟨y, hy⟩
      exact notMem_empty x.val (ha.subset x.property)
    exact ⟨⟨fromEmpty B hb A, (initial A ha A).2.elim _ _, (initial B hb B).2.elim _ _⟩⟩
  obtain ⟨g, hg, ag, rfl⟩ := present_map f ha
  let p : Rep A B := Rep.ofMap g hg ag
  have hp : ∀ x : A.carrier, (point (mk p) x).val = g x :=
    fun x => Option.some.inj (point_mk p x).symm
  have hb : BijOn g A.carrier B.carrier := by
    refine ⟨hg, ?_, ?_⟩
    · intro x hx y hy hxy
      have he : point (mk p) ⟨x, hx⟩ = point (mk p) ⟨y, hy⟩ :=
        Subtype.ext (by rw [hp, hp]; exact hxy)
      exact congrArg Subtype.val (h.1 he)
    · intro y hy
      obtain ⟨x, hx⟩ := h.2 ⟨y, hy⟩
      exact ⟨x, x.property, (hp x).symm.trans (congrArg Subtype.val hx)⟩
  obtain ⟨k, hk, ak, hl, hr⟩ := inverse_of_bijOn (smoothModel := smoothModel) A.compact ha hb
    (fun x hx => (ag x hx).self_of_nhds)
  refine ⟨⟨map k hk ak, ?_, ?_⟩⟩
  · apply mk_eq.mpr
    intro x hx
    exact (hl x hx).mono fun _ hz => congrArg some hz
  · apply mk_eq.mpr
    intro y hy
    exact (hr y hy).mono fun _ hz => congrArg some hz

theorem iso_iff_bijective [T2Space (X B.index)] (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective (point f) := by
  refine ⟨?_, iso_of_bijective f⟩
  rintro ⟨g, hl, hr⟩
  have h₁ : Function.LeftInverse (point g) (point f) := by
    intro x
    rw [← point_comp, hl, point_id]
  have h₂ : Function.RightInverse (point g) (point f) := by
    intro y
    rw [← point_comp, hr, point_id]
  exact ⟨h₁.injective, h₂.surjective⟩

end Wormholes.Spatial.Germ.Region
