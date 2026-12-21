module

public import Wormholes.ParityRecovery

/-!
# The adjoint of the collared graded swap

The two cylinders are self-adjoint and preserve parity. Thus opposite
parities give vanishing matrix coefficients, and the two remaining signs
agree. Density of homogeneous pure tensors extends the computation to the
whole tensor state space.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

/-- Equality of operators can be tested on all pairs of homogeneous inputs. -/
theorem ext_on_homogeneous_pure (A B : Obj) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {L T : 𝒵.evolution.stateSpace (disjointUnion.obj A B) →L[ℂ] Y}
    (h : ∀ (p q : Bool) (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B),
      (𝒵.gradedTensor.grade A).Homogeneous p x → (𝒵.gradedTensor.grade B).Homogeneous q y →
      L (𝒵.gradedTensor.pure A B x y) = T (𝒵.gradedTensor.pure A B x y)) : L = T := by
  let l : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B →L[ℂ] Y :=
    (L.postcomp (𝒵.evolution.stateSpace B)).comp (𝒵.gradedTensor.pure A B)
  let t : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B →L[ℂ] Y :=
    (T.postcomp (𝒵.evolution.stateSpace B)).comp (𝒵.gradedTensor.pure A B)
  have he := (𝒵.gradedTensor.grade A).continuousBilinearMap_ext_of_homogeneous (𝒵.gradedTensor.grade B) l t h
  apply 𝒵.gradedTensor.toFactorization.ext_on_pure
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

/-- On a homogeneous pair, the dagger has the sign of the forward swap. -/
theorem swap_dagger (A B : Obj) (t : ℝ) (ht : 0 < t) (p q : Bool)
    (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B)
    (hx : (𝒵.gradedTensor.grade A).Homogeneous p x) (hy : (𝒵.gradedTensor.grade B).Homogeneous q y) :
    𝒵.evolution.op (bordisms.dag (identities.collars.swap A B t)) (𝒵.gradedTensor.pure B A y x) =
      (if p && q then (-1 : ℂ) else 1) •
        𝒵.gradedTensor.pure A B (𝒵.evolution.op (cylinders.cyl A t) x) (𝒵.evolution.op (cylinders.cyl B t)
          y) := by
  rw [𝒵.evolution.adjoint]
  apply (innerSL_inj (𝕜 := ℂ)).mp
  apply 𝒵.ext_on_homogeneous_pure A B
  intro p' q' a b ha hb
  rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    𝒵.symmetry A B t ht p' q' a b ha hb, inner_smul_right, inner_smul_left,
    𝒵.gradedTensor.pure_inner, 𝒵.gradedTensor.pure_inner,
    ← ContinuousLinearMap.adjoint_inner_left (𝒵.evolution.op (cylinders.cyl A t)), ← 𝒵.evolution.adjoint,
    cylinders.self A t ht, ← ContinuousLinearMap.adjoint_inner_left (𝒵.evolution.op (cylinders.cyl B t)),
    ← 𝒵.evolution.adjoint, cylinders.self B t ht]
  by_cases hp : p = p'
  · subst p'
    by_cases hq : q = q'
    · subst q'
      cases p <;> cases q <;> simp [mul_comm]
    · rw [(𝒵.gradedTensor.grade B).inner_eq_zero_of_ne (𝒵.homogeneous_op hy (cylinders.cyl B t)) hb hq]
      simp
  · rw [(𝒵.gradedTensor.grade A).inner_eq_zero_of_ne (𝒵.homogeneous_op hx (cylinders.cyl A t)) ha hp]
    simp

/-- The adjoint and reversed swaps agree as realized operators. -/
theorem swap_dagger_eq (A B : Obj) (t : ℝ) (ht : 0 < t) :
    𝒵.evolution.op (bordisms.dag (identities.collars.swap A B t)) = 𝒵.evolution.op (identities.collars.swap
      B A t) := by
  apply 𝒵.ext_on_homogeneous_pure B A
  intro q p y x hy hx
  rw [𝒵.swap_dagger A B t ht p q x y hx hy, 𝒵.symmetry B A t ht q p y x hy hx, Bool.and_comm]

end Wormholes.TracePairingData.Realization
