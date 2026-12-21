module

public import Wormholes.SmoothGaugeOn
public import Wormholes.SmoothFiniteCover

/-!
# Assembly of gauges over finitely many connected components

Choosing once for each component avoids imposing compatibility between
different choices of a gauge on the same component.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Topology Set PinPoint.Stable

theorem gauge_global {M E H : Type*} [TopologicalSpace M]
    [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
    [CompactSpace M] [T2Space M] [Finite (ConnectedComponents M)]
    {π : E → M} {ρ : H → M}
    (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H} {A : Type*} (l : A → E) (r : A → H)
    (h : ∀ x : M, ∃ g : GaugeOn π ρ frameAxes₁ frameAxes₂ (connectedComponent x),
      ∀ (y : A) (hy : π (l y) ∈ connectedComponent x), g.map ⟨l y, hy⟩ = r y) :
    ∃ e : E ≃ₜ H, (∀ z, ρ (e z) = π z) ∧
      (∀ z, frameAxes₂.axis (e z) = frameAxes₁.axis z) ∧
      (∀ (q : FrameLifts) z, e (q • z) = q • e z) ∧ (∀ y, e (l y) = r y) := by
  let C (c : ConnectedComponents M) : Set M := ConnectedComponents.mk ⁻¹' {c}
  have hex : ∀ c : ConnectedComponents M, ∃ g : GaugeOn π ρ frameAxes₁ frameAxes₂ (C c),
      ∀ (y : A) (hy : π (l y) ∈ C c), g.map ⟨l y, hy⟩ = r y := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hc : C (ConnectedComponents.mk x) = connectedComponent x :=
      connectedComponents_preimage_singleton
    rw [hc]
    exact h x
  choose g hg using hex
  let f : E → H := fun z => (g (ConnectedComponents.mk (π z))).map ⟨z, rfl⟩
  have hf (c : ConnectedComponents M) (z : π ⁻¹' C c) :
      f z.val = (g c).map z := by
    obtain ⟨z, hz⟩ := z
    change ConnectedComponents.mk (π z) = c at hz
    subst c
    rfl
  have hbase (z : E) : ρ (f z) = π z := (g _).base _
  have haxes (z : E) : frameAxes₂.axis (f z) = frameAxes₁.axis z := (g _).axes _
  have hequiv (q : FrameLifts) (z : E) : f (q • z) = q • f z := by
    let c := ConnectedComponents.mk (π z)
    have hz : π z ∈ C c := rfl
    have hqz : π (q • z) ∈ C c := by simpa only [hp.map_smul] using hz
    rw [hf c ⟨q • z, hqz⟩, hf c ⟨z, hz⟩]
    exact (g c).equiv q ⟨z, hz⟩ hqz
  have hprescribed (y : A) : f (l y) = r y := hg _ y rfl
  have hcont : Continuous f := by
    apply continuous_of_continuousOn_iUnion_of_isOpen
      (s := fun c : ConnectedComponents M => π ⁻¹' C c)
    · intro c
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (g c).map.continuous.congr (fun z => (hf c z).symm)
    · intro c
      exact (isOpen_discrete (s := {c})).preimage
        (ConnectedComponents.continuous_coe.comp hp.continuous)
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨ConnectedComponents.mk (π z), rfl⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hπxy : π x = π y := (hbase x).symm.trans ((congrArg ρ hxy).trans (hbase y))
    obtain ⟨q, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hπxy
    have hq' : q = 1 := hq.isCancelSMul.right_cancel _ _ (f y)
      (by rw [← hequiv, hxy, one_smul])
    simp only [hq', one_smul]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := hp.surjective (ρ y)
    obtain ⟨q, hq'⟩ := hq.apply_eq_iff_mem_orbit.mp (hz.symm.trans (hbase z).symm)
    exact ⟨q • z, (hequiv q z).trans hq'⟩
  let : CompactSpace E := quotientCover_compact hp
  let : T2Space H := quotientCover_t2 hq
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have ce : Continuous e := hcont
  exact ⟨ce.homeoOfEquivCompactToT2, hbase, haxes, hequiv, hprescribed⟩

end Wormholes.SmoothOne
