module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A common Hilbert basis for commuting self-adjoint operators

One compact injective member suffices. Its finite-dimensional eigenspaces
are invariant under all the operators, so simultaneous diagonalization on
each of them gives a total orthogonal family of joint eigenspaces. Indexing
the resulting basis by its image keeps the index universe that of the
Hilbert space even when the parameter type is larger.
-/

@[expose] public noncomputable section

open Module.End Submodule
open scoped Function

namespace EuclideanSemigroup

variable {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem joint_span_invariant (T : α → E →ₗ[ℂ] E)
    (hs : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, Commute (T i) (T j))
    (K : Submodule ℂ E) [FiniteDimensional ℂ K] (hK : ∀ i x, x ∈ K → T i x ∈ K) :
    K ≤ ⨆ χ : α → ℂ, ⨅ i, eigenspace (T i) (χ i) := by
  let U (i : α) := (T i).restrict (hK i)
  have us : ∀ i, (U i).IsSymmetric := fun i => (hs i).restrict_invariant (hK i)
  have uc : Pairwise (Commute on U) := by
    intro i j _
    exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hc i j).eq (x : E))
  have ht := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute us uc
  rw [← K.map_subtype_top, ← ht, Submodule.map_iSup]
  refine iSup_le fun χ => le_iSup_of_le χ (le_iInf fun i => ?_)
  exact (Submodule.map_mono (iInf_le _ i)).trans
    (eigenspace_restrict_le_eigenspace (T i) (hK i) (χ i))

variable [CompleteSpace E]

private theorem hilbertBasis_of_orthogonal_finite (K : β → Submodule ℂ E)
    [∀ i, FiniteDimensional ℂ (K i)]
    (ho : OrthogonalFamily ℂ (fun i => K i) fun i => (K i).subtypeₗᵢ)
    (ht : (⨆ i, K i)ᗮ = ⊥) :
    ∃ (s : Set E) (b : HilbertBasis s ℂ E), ∀ i, ∃ j, b i ∈ K j := by
  let u (j : β) := stdOrthonormalBasis ℂ (K j)
  let v : (Σ j, Fin (Module.finrank ℂ (K j))) → E := fun a => (u a.1 a.2 : E)
  have hv : Orthonormal ℂ v :=
    ho.orthonormal_sigma_orthonormal (v_family := fun j => ⇑(u j)) (fun j => (u j).orthonormal)
  have hs : (⨆ j, K j) ≤ span ℂ (Set.range v) := by
    refine iSup_le fun j => ?_
    rw [← (K j).map_subtype_top, ← (u j).toBasis.span_eq, map_span]
    apply span_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨j,i⟩, rfl⟩
  have hbot : (span ℂ (Set.range ((↑) : Set.range v → E)))ᗮ = ⊥ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact eq_bot_iff.mpr ((orthogonal_le hs).trans ht.le)
  refine ⟨Set.range v, HilbertBasis.mkOfOrthogonalEqBot hv.toSubtypeRange hbot, ?_⟩
  rintro ⟨_, ⟨⟨j,i⟩, rfl⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact ⟨j, (u j i).property⟩

/-- A pairwise commuting family of self-adjoint operators with a compact
injective member admits a simultaneous Hilbert basis of eigenvectors. -/
theorem exists_joint_hilbertBasis (T : α → E →L[ℂ] E)
    (hs : ∀ i, IsSelfAdjoint (T i)) (hc : ∀ i j, Commute (T i) (T j))
    (a : α) (hk : IsCompactOperator (T a)) (hi : Function.Injective (T a)) :
    ∃ (s : Set E) (b : HilbertBasis s ℂ E) (μ : s → α → ℂ),
      ∀ i t, T t (b i) = μ i t • b i := by
  let L (i : α) := (T i).toLinearMap
  have ls : ∀ i, (L i).IsSymmetric := fun i => (hs i).isSymmetric
  have lc : ∀ i j, Commute (L i) (L j) := fun i j =>
    LinearMap.ext fun x => DFunLike.congr_fun (hc i j).eq x
  have finite (z : ℂ) : FiniteDimensional ℂ (eigenspace (L a) z) := by
    by_cases hz : z = 0
    · rw [hz, eigenspace_zero, LinearMap.ker_eq_bot.mpr (show Function.Injective (L a) from hi)]
      infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace hk z hz
  let K (χ : α → ℂ) := ⨅ i, eigenspace (L i) (χ i)
  let : ∀ χ, FiniteDimensional ℂ (K χ) := fun χ => by
    have := finite (χ a)
    exact Submodule.finiteDimensional_of_le (iInf_le (fun i => eigenspace (L i) (χ i)) a)
  have hle : (⨆ z, eigenspace (L a) z) ≤ ⨆ χ, K χ := by
    refine iSup_le fun z => ?_
    have := finite z
    exact joint_span_invariant L ls lc _ fun i _ hx =>
      mapsTo_genEigenspace_of_comm (lc a i) z 1 hx
  have ht : (⨆ χ, K χ)ᗮ = ⊥ :=
    eq_bot_iff.mpr ((orthogonal_le hle).trans
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hk (ls a)).le)
  obtain ⟨s,b,hb⟩ := hilbertBasis_of_orthogonal_finite K
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ls) ht
  choose μ hμ using hb
  exact ⟨s, b, μ, fun i t => mem_eigenspace_iff.mp ((mem_iInf _).mp (hμ i) t)⟩

end EuclideanSemigroup
