module

public import Mathlib

/-!
# Reconstruction of an antiunitary from conjugate cylinders

The domain and codomain are independent complex Hilbert spaces. A family
of conjugate-linear cylinder maps with the prescribed cross-inner products
has pointwise limits because its difference norms agree with those of the
linear cylinder semigroup. The limit is an antiunitary when the positive
joint ranges are dense.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Wormholes

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Reconstruct an antiunitary between independent Hilbert spaces from
conjugate-linear positive cylinders. Neither its existence nor strong
convergence of the conjugate cylinders is assumed. -/
theorem exists_antiunitary_of_conjugate_cylinders
    (C : ℝ → H →L[ℂ] H) (J : ℝ → H →L⋆[ℂ] K)
    (hstrong : ∀ x : H, Tendsto (fun t => C t x) (𝓝[>] 0) (𝓝 x))
    (hadd : ∀ s t, 0 < s → 0 < t → C (s + t) = (C s).comp (C t))
    (hself : ∀ t, 0 < t → IsSelfAdjoint (C t))
    (hinner : ∀ s t, 0 < s → 0 < t → ∀ x y : H,
      inner ℂ (J s x) (J t y) = inner ℂ (C (s + t) y) x)
    (hcompat : ∀ s t, 0 < s → 0 < t → ∀ x : H,
      J s (C t x) = J (s + t) x)
    (hdense : Dense {z : K | ∃ t : ℝ, 0 < t ∧ z ∈ Set.range (J t)}) :
    ∃ j : H ≃ₗᵢ⋆[ℂ] K,
      (∀ t : ℝ, 0 < t → ∀ x : H, J t x = j (C t x)) ∧
      (∀ x : H, Tendsto (fun t => J t x) (𝓝[>] 0) (𝓝 (j x))) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hcross (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : H) :
      inner ℂ (J s x) (J t y) = inner ℂ (C t y) (C s x) := by
    calc
      inner ℂ (J s x) (J t y) = inner ℂ (C s (C t y)) x := by
        rw [hinner s t hs ht x y, hadd s t hs ht, ContinuousLinearMap.comp_apply]
      _ = inner ℂ (C t y) ((C s).adjoint x) :=
        ((C s).adjoint_inner_right (C t y) x).symm
      _ = inner ℂ (C t y) (C s x) := by
        rw [show (C s).adjoint = C s from hself s hs]
  have hnorm (t : ℝ) (ht : 0 < t) (x : H) : ‖J t x‖ = ‖C t x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      hcross t t ht ht x x]
  have hdiff (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : H) :
      ‖J s x - J t x‖ = ‖C s x - C t x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
      hnorm s hs x, hnorm t ht x, hcross s t hs ht x x,
      inner_re_symm (𝕜 := ℂ) (C t x) (C s x)]
  have hlim (x : H) : ∃ z : K, Tendsto (fun t => J t x) (𝓝[>] 0) (𝓝 z) := by
    rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff',
      tendsto_uniformity_iff_dist_tendsto_zero]
    have hc := (hstrong x).cauchy_map
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero] at hc
    apply hc.congr'
    filter_upwards [hpos.prod_mk hpos] with p hp
    simp only [dist_eq_norm]
    exact (hdiff p.1 p.2 hp.1 hp.2 x).symm
  choose j hj using hlim
  let f : H →ₗ⋆[ℂ] K :=
    { toFun := j
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hj (x + y))
        simpa only [map_add] using (hj x).add (hj y)
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (hj (a • x))
        simpa only [map_smulₛₗ] using (hj x).const_smul ((starRingEnd ℂ) a) }
  have hf_norm (x : H) : ‖f x‖ = ‖x‖ := by
    apply tendsto_nhds_unique (hj x).norm
    apply (hstrong x).norm.congr'
    filter_upwards [hpos] with t ht
    exact (hnorm t ht x).symm
  let e : H →ₗᵢ⋆[ℂ] K := { f with norm_map' := hf_norm }
  have hfactor (t : ℝ) (ht : 0 < t) (x : H) : J t x = e (C t x) := by
    have hleft : Tendsto (fun s => J t (C s x)) (𝓝[>] 0) (𝓝 (J t x)) :=
      (J t).continuous.continuousAt.tendsto.comp (hstrong x)
    apply tendsto_nhds_unique hleft
    apply (hj (C t x)).congr'
    filter_upwards [hpos] with s hs
    rw [hcompat s t hs ht x, hcompat t s ht hs x, add_comm s t]
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hsubset : {z : K | ∃ t : ℝ, 0 < t ∧ z ∈ Set.range (J t)} ⊆ Set.range e := by
    rintro z ⟨t, ht, x, rfl⟩
    exact ⟨C t x, (hfactor t ht x).symm⟩
  have hsurj : Function.Surjective e := fun z =>
    (closure_minimal hsubset hclosed) (hdense z)
  refine ⟨LinearIsometryEquiv.ofSurjective e hsurj, ?_, ?_⟩
  · exact hfactor
  · exact hj

end Wormholes
