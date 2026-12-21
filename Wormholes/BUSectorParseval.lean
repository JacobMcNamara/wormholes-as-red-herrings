module

public import Wormholes.BUSectorFunctor

/-!
# Matrix coefficients and Parseval's formula for a sector resolution

For any fixed sector μ, composing with fixed arrows on the two sides
reduces a coefficient to an endomorphism of μ. Evaluating at a predual
vector nonzero on the identity recovers its scalar continuously. The
weak-star resolution thus gives the Hilbert-space expansion of the
pairing on Hom(μ, X).
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X Y : CBU.{w} bordisms partitionFunction traceFolds} (h : IsSector μ)

include h in
theorem IsSector.exists_test : ∃ ψ : Predual μ μ, weak (𝟙 μ) ψ ≠ 0 := by
  by_contra! he
  apply h.1
  apply (homDual μ μ).injective
  rw [map_zero]
  exact ContinuousLinearMap.ext he

/-- The matrix coefficient of postcomposition on a multiplicity Hilbert space. -/
def sectorCoeff (a : μ ⟶ X) (b : μ ⟶ Y) : (X ⟶ Y) →ₗ[ℂ] ℂ :=
  letI := sectorInner h Y
  (innerSL ℂ b).toLinearMap.comp (Linear.leftComp ℂ Y a)

theorem sectorCoeff_apply (a : μ ⟶ X) (b : μ ⟶ Y) (u : X ⟶ Y) :
    sectorCoeff h a b u = sectorGram h b (a ≫ u) := rfl

theorem sectorCoeff_continuous (a : μ ⟶ X) (b : μ ⟶ Y) :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => sectorCoeff h a b (fromWeak φ)) := by
  obtain ⟨ψ,hψ⟩ := IsSector.exists_test h
  have hc := (WeakDual.eval_continuous ψ).comp
    (normal_postcomp (dagger b) (f := fun φ : WeakDual ℂ (Predual X Y) => a ≫ fromWeak φ)
      (continuous_weak_precomp a))
  have he (φ : WeakDual ℂ (Predual X Y)) :
      weak ((a ≫ fromWeak φ) ≫ dagger b) ψ / weak (𝟙 μ) ψ =
        sectorCoeff h a b (fromWeak φ) := by
    rw [sectorGram_spec h b (a ≫ fromWeak φ)]
    change (weakLinear μ μ (sectorGram h b (a ≫ fromWeak φ) • 𝟙 μ)) ψ / _ = _
    rw [map_smul]
    change sectorGram h b (a ≫ fromWeak φ) * weak (𝟙 μ) ψ / weak (𝟙 μ) ψ =
      sectorGram h b (a ≫ fromWeak φ)
    exact mul_div_cancel_right₀ _ hψ
  exact (hc.div_const (weak (𝟙 μ) ψ)).congr he

theorem sectorCoeff_range (a b : μ ⟶ X) (v : SectorIn X) :
    sectorCoeff h a b v.range = sectorGram h (b ≫ dagger v.inclusion) (a ≫ dagger v.inclusion) := by
  apply smul_left_injective ℂ h.1
  change sectorGram h b (a ≫ v.range) • 𝟙 μ =
    sectorGram h (b ≫ dagger v.inclusion) (a ≫ dagger v.inclusion) • 𝟙 μ
  rw [← sectorGram_spec, ← sectorGram_spec, dagger_comp, dagger_dagger, SectorIn.range]
  simp only [Category.assoc]

theorem SectorResolution.parseval (d : SectorResolution X) (a b : μ ⟶ X) :
    HasSum (fun i : d.occurrences =>
      sectorGram h (b ≫ dagger i.val.inclusion) (a ≫ dagger i.val.inclusion)) (sectorGram h b a) := by
  have hn : Tendsto (fun s : Finset d.occurrences => weak (∑ i ∈ s, i.val.range))
      atTop (𝓝 (weak (𝟙 X))) := by
    have he (s : Finset d.occurrences) :
        weak (∑ i ∈ s, i.val.range) = ∑ i ∈ s, weak i.val.range :=
      map_sum (weakLinear X X) (fun i : d.occurrences => i.val.range) s
    simp_rw [he]
    exact d.normal
  have ht := (sectorCoeff_continuous h a b).continuousAt.tendsto.comp hn
  change Tendsto (fun s : Finset d.occurrences =>
    sectorCoeff h a b (fromWeak (weak (∑ i ∈ s, i.val.range)))) atTop
    (𝓝 (sectorCoeff h a b (fromWeak (weak (𝟙 X))))) at ht
  simp only [fromWeak_weak, map_sum, sectorCoeff_range] at ht
  rw [sectorCoeff_apply, Category.comp_id] at ht
  exact ht

end Wormholes.TracePairingData.CBU
