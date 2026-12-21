module

public import Wormholes.SliceInverseIdentities

/-!
# Matrix coefficients of 𝒯̂_{A ⊔ B}(x ⊗ y)

Apply the two inverse identities to the families (eᵢ), (fⱼ) and
(eᵢ ⊗ fⱼ). Evaluating the double sum in two orders gives the product
formula for the matrix coefficient on the tensor product.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
    (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B : Obj}

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 1000000

local instance dualGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance dualNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance dualModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) := Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)
local instance dualMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction
local instance dualEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance dualEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (dualEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance dualEndRing : Ring (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance dualEndSemigroup : Semigroup (𝒵₁.EndNat 𝒵₂) := (dualEndRing 𝒵₁ 𝒵₂).toSemigroup
local instance dualEndNormed : NormedSpace ℂ (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance dualEndModule : Module ℂ (𝒵₁.EndNat 𝒵₂) := (dualEndNormed 𝒵₁ 𝒵₂).toModule
local instance dualEndAct : MulAction ℂ (𝒵₁.EndNat 𝒵₂) :=
  (dualEndModule 𝒵₁ 𝒵₂).toDistribMulAction.toMulAction
local instance dualEndSMul : SMul ℂ (𝒵₁.EndNat 𝒵₂) := (dualEndAct 𝒵₁ 𝒵₂).toSMul

private theorem reorder_four {E : Type*} [Semigroup E] (a b c d : E)
    (hab : Commute a b) (hac : Commute a c) : (a * b) * (c * d) = (b * c) * (a * d) := by
  calc
    _ = (a * (b * c)) * d := by simp only [mul_assoc]
    _ = ((b * c) * a) * d := by rw [(hab.mul_right hac).eq]
    _ = _ := by simp only [mul_assoc]

private theorem dualSlice_tensor_of_tensorSum_mem
    {I J : Type*} [Fintype I] [Fintype J]
    (e : I → 𝒵₁.evolution.stateSpace A) (f : J → 𝒵₁.evolution.stateSpace B)
    (he : 𝒵₁.TensorSumInPreparedSubspace A e) (hf : 𝒵₁.TensorSumInPreparedSubspace B f)
    (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B)
    (hex : ∑ i, inner ℂ (e i) x • e i = x)
    (hfy : ∑ j, inner ℂ (f j) y • f j = y) :
    𝒵₁.dualSlice (𝒵₁.gradedTensor.pure A B x y) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₁.dualSlice x x * 𝒵₁.dualSlice y y := by
  classical
  let p := 𝒵₁.gradedTensor.pure A B x y
  let g : I × J → 𝒵₁.evolution.stateSpace (disjointUnion.obj A B) := fun ij => 𝒵₁.gradedTensor.pure A B
    (e ij.1) (f ij.2)
  have hg : 𝒵₁.TensorSumInPreparedSubspace (disjointUnion.obj A B) g := 𝒵₁.tensorSum_mem_pure A B e f he hf
  have hgp : ∑ ij, inner ℂ (g ij) p • g ij = p := by
    simpa only [hex, hfy] using (𝒵₁.sum_pure_expansion A B e f x y).symm
  let v : I × J → 𝒵₁.EndNat 𝒵₁ := fun ij => 𝒵₁.dualSlice p (g ij)
  let r : I × J → 𝒵₁.EndNat 𝒵₁ := fun kl => 𝒵₁.dualSlice (e kl.1) x * 𝒵₁.dualSlice (f kl.2) y
  let a : (I × J) → (I × J) → 𝒵₁.EndNat 𝒵₁ := fun kl ij => 𝒵₁.slice 𝒵₁ (g kl) (g ij)
  have hrow (ij : I × J) :
      ∑ kl, a kl ij * r kl = inner ℂ (g ij) p • (1 : 𝒵₁.EndNat 𝒵₁) := by
    dsimp only [a, r, g, p]
    rw [Fintype.sum_prod_type]
    simp only [𝒵₁.slice_tensor]
    calc
      _ = ∑ k, ∑ l, (𝒵₁.slice 𝒵₁ (e k) (e ij.1) * 𝒵₁.dualSlice (e k) x) *
          (𝒵₁.slice 𝒵₁ (f l) (f ij.2) * 𝒵₁.dualSlice (f l) y) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        exact reorder_four (E := 𝒵₁.EndNat 𝒵₁) _ _ _ _
          (𝒵₁.slice_commute 𝒵₁ (f l) (f ij.2) (e k) (e ij.1))
          (𝒵₁.slice_commute 𝒵₁ (f l) (f ij.2)
            (𝒵₁.𝒯 A (e k)) (𝒵₁.𝒯 A x))
      _ = (∑ k, 𝒵₁.slice 𝒵₁ (e k) (e ij.1) * 𝒵₁.dualSlice (e k) x) *
          (∑ l, 𝒵₁.slice 𝒵₁ (f l) (f ij.2) * 𝒵₁.dualSlice (f l) y) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = _ := by
        rw [𝒵₁.slice_inverse_left e he x (e ij.1) hex,
          𝒵₁.slice_inverse_left f hf y (f ij.2) hfy, 𝒵₁.gradedTensor.pure_inner]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
        rw [mul_comm (inner ℂ (f ij.2) y)]
  have hcol (kl : I × J) :
      ∑ ij, v ij * a kl ij = inner ℂ p (g kl) • (1 : 𝒵₁.EndNat 𝒵₁) :=
    𝒵₁.slice_inverse_right g hg p (g kl) hgp
  have hdouble :
      (∑ ij, v ij * (∑ kl, a kl ij * r kl)) =
        ∑ kl, (∑ ij, v ij * a kl ij) * r kl := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp_rw [hrow, hcol] at hdouble
  have hleft : 𝒵₁.dualSlice p p = ∑ ij, inner ℂ (g ij) p • v ij := by
    calc
      _ = 𝒵₁.dualSlice p (∑ ij, inner ℂ (g ij) p • g ij) := congrArg (𝒵₁.dualSlice p) hgp.symm
      _ = _ := by rw [𝒵₁.dualSlice_sum_right]; simp only [𝒵₁.dualSlice_smul_right, v]
  have hx : 𝒵₁.dualSlice x x = ∑ i, inner ℂ x (e i) • 𝒵₁.dualSlice (e i) x := by
    calc
      _ = 𝒵₁.dualSlice (∑ i, inner ℂ (e i) x • e i) x :=
        congrArg (fun z => 𝒵₁.dualSlice z x) hex.symm
      _ = _ := by
        rw [𝒵₁.dualSlice_sum_left]
        simp only [𝒵₁.dualSlice_smul_left, ← starRingEnd_apply, inner_conj_symm]
  have hy : 𝒵₁.dualSlice y y = ∑ j, inner ℂ y (f j) • 𝒵₁.dualSlice (f j) y := by
    calc
      _ = 𝒵₁.dualSlice (∑ j, inner ℂ (f j) y • f j) y :=
        congrArg (fun z => 𝒵₁.dualSlice z y) hfy.symm
      _ = _ := by
        rw [𝒵₁.dualSlice_sum_left]
        simp only [𝒵₁.dualSlice_smul_left, ← starRingEnd_apply, inner_conj_symm]
  have hright : 𝒵₁.dualSlice x x * 𝒵₁.dualSlice y y =
      ∑ kl, inner ℂ p (g kl) • r kl := by
    rw [hx, hy, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [p, g, r, 𝒵₁.gradedTensor.pure_inner, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (inner ℂ y (f j))]
  rw [hleft, hright]
  simpa only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul] using hdouble

/-- The product formula for x and y each fixed by a Hilbert–Schmidt projector. -/
theorem slice_conjugate_tensor (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B)
    (hx : 𝒵₁.FixedByHSProjector A x) (hy : 𝒵₁.FixedByHSProjector B y) :
    𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 _ (𝒵₁.gradedTensor.pure A B x y))
      (𝒵₁.𝒯 _ (𝒵₁.gradedTensor.pure A B x y)) =
      𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 A x) (𝒵₁.𝒯 A x) *
        𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 B y) (𝒵₁.𝒯 B y) := by
  obtain ⟨n, e, he, hex⟩ := 𝒵₁.exists_tensorSum_mem A x hx
  obtain ⟨m, f, hf, hfy⟩ := 𝒵₁.exists_tensorSum_mem B y hy
  exact dualSlice_tensor_of_tensorSum_mem 𝒵₁ e f he hf x y hex hfy

end Wormholes.TracePairingData.Realization
