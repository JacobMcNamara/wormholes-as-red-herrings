module

public import Wormholes.BUSectorFunctor
public import Wormholes.BUCornerSum

/-!
# Canonical multiplicity basis of a sum of copies of a simple object

The inclusions are orthonormal.  An arrow orthogonal to every inclusion
has zero adjoint by the direct sum's extensionality theorem.  This gives a
Hilbert basis for any small indexing type, including the empty type.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ : CBU.{w} bordisms partitionFunction traceFolds} (h : IsSector μ) (κ : Type w)

/-- A summand inclusion viewed as a vector of the multiplicity space. -/
def copyVector (i : κ) : (multiplicity h (sum (fun _ : κ => μ))).space :=
  ιSum (fun _ : κ => μ) i

theorem copyVector_orthonormal : Orthonormal ℂ (copyVector h κ) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  apply smul_left_injective ℂ h.1
  change sectorGram h (ιSum (fun _ : κ => μ) i) (ιSum (fun _ : κ => μ) j) • 𝟙 μ =
    (if i = j then (1 : ℂ) else 0) • 𝟙 μ
  rw [← sectorGram_spec]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, one_smul, ιSum_dagger]
  · rw [ite_eq_right hij, zero_smul, ιSum_dagger_ne _ (Ne.symm hij)]

theorem copyVector_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range (copyVector h κ)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  let g : μ ⟶ sum (fun _ : κ => μ) := f
  have hd : dagger g = 0 := by
    apply sum_hom_ext (fun _ : κ => μ)
    intro i
    have ho := (Submodule.mem_orthogonal' _ _).mp hf (copyVector h κ i)
      (Submodule.subset_span ⟨i, rfl⟩)
    change sectorGram h g (ιSum (fun _ : κ => μ) i) = 0 at ho
    rw [sectorGram_spec h, ho, zero_smul, Limits.comp_zero]
  have hg := congrArg dagger hd
  rw [dagger_dagger, dagger_zero] at hg
  exact hg

/-- The copy inclusions form a Hilbert basis of the multiplicity space. -/
def copyBasis : HilbertBasis κ ℂ (multiplicity h (sum (fun _ : κ => μ))).space :=
  HilbertBasis.mkOfOrthogonalEqBot (copyVector_orthonormal h κ)
    (copyVector_orthogonal_eq_bot h κ)

@[simp] theorem copyBasis_apply (i : κ) :
    copyBasis h κ i = ιSum (fun _ : κ => μ) i := by
  unfold copyBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

variable {κ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Identify a Hilbert space with the multiplicity of copies indexed by its
basis.  No countability or dimension requirement is imposed on the basis. -/
def copyEquiv (b : HilbertBasis κ ℂ V) :
    V ≃ₗᵢ[ℂ] (multiplicity h (sum (fun _ : κ => μ))).space :=
  b.repr.trans (copyBasis h κ).repr.symm

@[simp] theorem copyEquiv_apply (b : HilbertBasis κ ℂ V) (i : κ) :
    copyEquiv h b (b i) = ιSum (fun _ : κ => μ) i := by
  classical
  rw [← copyBasis_apply h κ]
  apply (copyBasis h κ).repr.injective
  change (copyBasis h κ).repr ((copyBasis h κ).repr.symm (b.repr (b i))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self, HilbertBasis.repr_self]

end Wormholes.TracePairingData.CBU
