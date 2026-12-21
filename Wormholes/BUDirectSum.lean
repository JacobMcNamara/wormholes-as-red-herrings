module

public import Wormholes.BUSums
public import Wormholes.LpSigma

/-!
# Arbitrary direct sums of baby-universe objects

Flattening the sigma index gives the Hilbert direct sum on every regular
space. Its canonical inclusions intertwine the right commutant, and their
orthogonal range projections sum strongly to the identity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 700000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type w} (X : ι → BUSum.{w} bordisms partitionFunction traceFolds)

/-- The direct sum of a family of formal Hilbert sums. -/
def sum : BUSum.{w} bordisms partitionFunction traceFolds where
  Index := Σ i, (X i).Index
  summand a := (X a.1).summand a.2

/-- Identify the regular space of the direct sum with the iterated Hilbert sum. -/
def flatten (A : Obj) : lp (fun i => (X i).overlapSpace A) 2 ≃ₗᵢ[ℂ] (sum X).overlapSpace A :=
  lpSigma (fun a : Σ i, (X i).Index => bordisms.HSHom partitionFunction A ((X a.1).summand a.2))

@[simp]
theorem flatten_apply (A : Obj) (x : lp (fun i => (X i).overlapSpace A) 2)
    (a : (sum X).Index) : flatten X A x a = x a.1 a.2 := rfl

@[simp]
theorem flatten_symm_apply (A : Obj) (x : (sum X).overlapSpace A) (i : ι) (j : (X i).Index) :
    (flatten X A).symm x i j = x ⟨i,j⟩ := rfl

/-- The canonical inclusion of one summand. -/
def ιSum (i : ι) : X i ⟶ sum X :=
  mkHom (fun A => (flatten X A).toLinearIsometry.toContinuousLinearMap.comp
    (lp.singleContinuousLinearMap ℂ (fun j => (X j).overlapSpace A) 2 i))
    (M := 1) (fun A => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖flatten X A (lp.single 2 i x)‖ ≤ 1 * ‖x‖
      rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num), one_mul]) (by
      intro A B U h x
      apply lp.ext
      funext a
      rcases a with ⟨j,k⟩
      change (lp.single (E := fun j => (X j).overlapSpace A) 2 i ((X i).right U h x)) j k =
        U ((X j).summand k) ((lp.single (E := fun j => (X j).overlapSpace B) 2 i x) j k)
      by_cases hj : j = i
      · subst j
        rw [lp.single_apply_self, lp.single_apply_self]
        rfl
      · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj]
        exact (map_zero _).symm)

@[simp]
theorem ιSum_apply (i : ι) (A : Obj) (x : (X i).overlapSpace A) :
    (ιSum X i).val A x = flatten X A (lp.single 2 i x) := rfl

/-- Each inclusion is an isometry on every regular Hilbert space. -/
theorem ιSum_isometry (i : ι) (A : Obj) : Isometry ((ιSum X i).val A) := by
  change Isometry ((flatten X A) ∘ lp.single (E := fun j => (X j).overlapSpace A) 2 i)
  exact (flatten X A).isometry.comp (lp.isometry_single (E := fun j => (X j).overlapSpace A) (p := 2) i)

/-- The adjoint inclusion extracts the corresponding Hilbert-sum coordinate. -/
@[simp]
theorem dagger_ιSum_apply (i : ι) (A : Obj) (x : (sum X).overlapSpace A) :
    (dagger (ιSum X i)).val A x = (flatten X A).symm x i := by
  apply ext_inner_left ℂ
  intro y
  rw [dagger_apply, ContinuousLinearMap.adjoint_inner_right, ιSum_apply,
    LinearIsometryEquiv.inner_map_eq_flip, lp.inner_single_left]

@[simp]
theorem ιSum_dagger (i : ι) : ιSum X i ≫ dagger (ιSum X i) = 𝟙 (X i) := by
  apply arrow_ext
  intro A x
  simp only [comp_apply, dagger_ιSum_apply, ιSum_apply,
    LinearIsometryEquiv.symm_apply_apply, lp.single_apply_self, id_apply]

/-- Different summands are orthogonal. -/
theorem ιSum_dagger_ne {i j : ι} (h : i ≠ j) :
    ιSum X i ≫ dagger (ιSum X j) = 0 := by
  apply arrow_ext
  intro A x
  simp only [comp_apply, dagger_ιSum_apply, ιSum_apply,
    LinearIsometryEquiv.symm_apply_apply, lp.single_apply_ne _ _ _ h.symm]
  rfl

/-- The orthogonal range projections of all inclusions sum strongly to the identity. -/
theorem hasSum_ιSum_dagger (A : Obj) (x : (sum X).overlapSpace A) :
    HasSum (fun i => (dagger (ιSum X i) ≫ ιSum X i).val A x) x := by
  simpa only [comp_apply, ιSum_apply, dagger_ιSum_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
    using (flatten X A).toLinearIsometry.toContinuousLinearMap.hasSum
      (lp.hasSum_single ENNReal.ofNat_ne_top ((flatten X A).symm x))

/-- An arrow out of a direct sum is determined by its restrictions to the summands. -/
theorem sum_hom_ext {Y : BUSum.{w} bordisms partitionFunction traceFolds} {f g : sum X ⟶ Y}
    (h : ∀ i, ιSum X i ≫ f = ιSum X i ≫ g) : f = g := by
  apply arrow_ext
  intro A x
  have he : (f.val A).comp (flatten X A).toLinearIsometry.toContinuousLinearMap =
      (g.val A).comp (flatten X A).toLinearIsometry.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) (𝕜 := ℂ) ENNReal.ofNat_ne_top
    intro i
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg (fun k : X i ⟶ Y => k.val A y) (h i)
  have hx := DFunLike.congr_fun he ((flatten X A).symm x)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply] using hx

end Wormholes.TracePairingData.BUSum
