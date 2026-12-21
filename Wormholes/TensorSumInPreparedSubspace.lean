module

public import Wormholes.SliceDetection
public import Wormholes.HSProjectorRank
public import Wormholes.HilbertSchmidtProjectors

/-!
# When does ∑ᵢ eᵢ ⊗ 𝒯̂_A eᵢ lie in the closed span of manifold states?

By the identification of morphisms A → A with states on A ⊔ Ā, this
holds precisely when some Hilbert–Schmidt morphism acts on ℋ̃_A by
∑ᵢ |eᵢ⟩⟨eᵢ|. The family need only be finite. For an orthonormal family
this operator is the orthogonal projector onto its span. We use the
criterion for tensor products and in the proof of Theorem 1.1(c).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

open EuclideanEvolution

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)
  {I J : Type*} [Fintype I] [Fintype J]

/-- ∑ᵢ eᵢ ⊗ 𝒯̂_A eᵢ lies in the closed span of manifold states on A ⊔ Ā. -/
def TensorSumInPreparedSubspace (A : Obj) (e : I → 𝒵.evolution.stateSpace A) : Prop :=
  (∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))) ∈
    preparedSubspace (𝒵.evolution.prepare (disjointUnion.obj A (kets.bar A)))

theorem inner_tensorSum (A : Obj) (e : I → 𝒵.evolution.stateSpace A) (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.gradedTensor.pure A (kets.bar A) y (𝒵.𝒯 A x))
        (∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))) =
      inner ℂ y (∑ i, inner ℂ (e i) x • e i) := by
  simp only [inner_sum, inner_smul_right, 𝒵.gradedTensor.pure_inner, 𝒵.inner_𝒯]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem tensorSum_norm_sq (A : Obj) (e : I → 𝒵.evolution.stateSpace A) (he : Orthonormal ℂ e) :
    ‖∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))‖ ^ 2 =
      (Fintype.card I : ℝ) := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp [𝒵.inner_tensorSum, orthonormal_iff_ite.mp he, he.1]

/-- The image of 𝒞_BU^HS(A → B) in ℋ̃_{B ⊔ Ā} is the closed span
of manifold states. Every bordism ∅ → B ⊔ Ā is |N⟩_Bord for some N ∶ A → B. -/
theorem prepared_iff_ket (A B : Obj) (w : 𝒵.evolution.stateSpace (disjointUnion.obj B (kets.bar A))) :
    w ∈ preparedSubspace (𝒵.evolution.prepare (disjointUnion.obj B (kets.bar A))) ↔
      ∃ a : bordisms.HSHom partitionFunction A B, (𝒵.presentation A B).ketEmbedding a = w := by
  let k : bordisms.Hom A B → 𝒵.evolution.stateSpace (disjointUnion.obj B (kets.bar A)) :=
    fun f => 𝒵.evolution.op (kets.ketBordism A B f) 𝒵.evolution.one
  have hr : Set.range k = Set.range (𝒵.evolution.prepare (disjointUnion.obj B (kets.bar A))) := by
    ext v
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨spatial.prepare _ (kets.ketBordism A B f), by simp [prepare, k]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(kets.ketBordism A B).symm ((spatial.prepare _).symm s), by simp [prepare, k]⟩
  have hk : ∀ f g, inner ℂ (k f) (k g) = (bordisms.homKernel partitionFunction A B).value f g :=
    fun f g => by rw [bordisms.homKernel_value]; exact kets.inner_ketBordism 𝒵.evolution f g
  have hp : preparedSubspace (𝒵.evolution.prepare (disjointUnion.obj B (kets.bar A))) = preparedSubspace k := by
    unfold preparedSubspace
    rw [hr]
  rw [hp, ← range_realizationEmbedding _ _ hk, LinearMap.mem_range]
  rfl

/-- Under the ket identification the sum corresponds to a morphism
acting by ∑ᵢ |eᵢ⟩⟨eᵢ|. -/
theorem tensorSum_mem_iff (A : Obj) (e : I → 𝒵.evolution.stateSpace A) :
    𝒵.TensorSumInPreparedSubspace A e ↔ ∃ a : bordisms.HSHom partitionFunction A A, ∀ x,
      (𝒵.presentation A A).action a x = ∑ i, inner ℂ (e i) x • e i := by
  rw [TensorSumInPreparedSubspace, 𝒵.prepared_iff_ket A A]
  apply exists_congr
  intro a
  let k : 𝒵.evolution.stateSpace (disjointUnion.obj A (kets.bar A)) := (𝒵.presentation A A).ketEmbedding a
  let w := ∑ i, 𝒵.gradedTensor.pure A (kets.bar A) (e i) (𝒵.𝒯 A (e i))
  have hc (x y : 𝒵.evolution.stateSpace A) :
      inner ℂ (𝒵.gradedTensor.pure A (kets.bar A) y (𝒵.𝒯 A x)) k =
        inner ℂ y ((𝒵.presentation A A).action a x) :=
    ((𝒵.presentation A A).action_matrix_coeff a x y).symm
  change k = w ↔ _
  constructor
  · intro h x
    apply ext_inner_left ℂ
    intro y
    rw [← hc, h]
    exact 𝒵.inner_tensorSum A e x y
  · intro h
    have he : innerSLFlip ℂ k = innerSLFlip ℂ w := by
      apply ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr (𝒵.gradedTensor.pure_dense A (kets.bar A)))
      rintro _ ⟨y, z, rfl⟩
      obtain ⟨x, rfl⟩ := (𝒵.𝒯 A).surjective z
      rw [innerSLFlip_apply_apply, innerSLFlip_apply_apply, hc, h]
      exact (𝒵.inner_tensorSum A e x y).symm
    exact ext_inner_left ℂ (fun v => DFunLike.congr_fun he v)

/-- Orthogonal expansion of a projected state in the ambient Hilbert space. -/
theorem liftProjector_eq_sum (Y : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (e : OrthonormalBasis I ℂ (imageHilbert 𝒵.presentation Y)) (x : 𝒵.evolution.stateSpace Y.obj) :
    liftProjector 𝒵.presentation Y x = ∑ i, inner ℂ (e i).val x • (e i).val := by
  let T := liftProjector 𝒵.presentation Y
  have hsum := congrArg (fun z : projSpace T => (z : 𝒵.evolution.stateSpace Y.obj))
    (e.sum_repr' (projRetract T (liftProjector_idem 𝒵.presentation Y) x))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
    projRetract_apply] at hsum
  have he (i) : inner ℂ (e i).val (T x) = inner ℂ (e i).val x := by
    have hself : T.adjoint = T := liftProjector_adjoint 𝒵.presentation Y
    rw [← ContinuousLinearMap.adjoint_inner_left, hself, projSpace_fixed]
  simpa only [he] using hsum.symm

/-- Apply the criterion to an orthonormal basis of the image of a
Hilbert–Schmidt projector on ℋ̃_A. -/
theorem tensorSum_mem_of_hsProjector (Y : ProjectorImage bordisms partitionFunction identities.traceFolds)
    {a : bordisms.HSHom partitionFunction Y.obj Y.obj} (ha : regularL partitionFunction identities.traceFolds
      a = Y.projector)
    (e : OrthonormalBasis I ℂ (imageHilbert 𝒵.presentation Y)) :
    𝒵.TensorSumInPreparedSubspace Y.obj (fun i => (e i).val) := by
  apply (𝒵.tensorSum_mem_iff _ _).mpr
  refine ⟨a, fun x => ?_⟩
  have hact : (𝒵.presentation Y.obj Y.obj).action a = liftProjector 𝒵.presentation Y := by
    rw [← lift_regular identities.traceFolds 𝒵.presentation]
    exact (lift_eq_iff 𝒵.presentation _ Y.isProjector.mem).mpr ha
  rw [hact]
  exact 𝒵.liftProjector_eq_sum Y e x

/-- If a Hilbert–Schmidt projector fixes x, choose an orthonormal
basis of its image and expand x in that basis. -/
theorem exists_orthonormal_tensorSum_mem (A : Obj) (x : 𝒵.evolution.stateSpace A)
    (hx : 𝒵.FixedByHSProjector A x) :
    ∃ n : ℕ, ∃ e : Fin n → 𝒵.evolution.stateSpace A, Orthonormal ℂ e ∧ 𝒵.TensorSumInPreparedSubspace A e ∧
      ∑ i, inner ℂ (e i) x • e i = x := by
  obtain ⟨p, hp, ⟨a, ha⟩, hfix⟩ := hx
  let Y : ProjectorImage bordisms partitionFunction identities.traceFolds := ⟨A, p, hp⟩
  let _ : FiniteDimensional ℂ (imageHilbert 𝒵.presentation Y) :=
    finiteDimensional_image_of_hsProjector 𝒵.presentation hp ha
  let e := stdOrthonormalBasis ℂ (imageHilbert 𝒵.presentation Y)
  refine ⟨_, fun i => (e i).val, ?_, 𝒵.tensorSum_mem_of_hsProjector Y ha e, ?_⟩
  · exact orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp e.orthonormal i j)
  · exact (𝒵.liftProjector_eq_sum Y e x).symm.trans hfix

theorem exists_tensorSum_mem (A : Obj) (x : 𝒵.evolution.stateSpace A) (hx : 𝒵.FixedByHSProjector A x) :
    ∃ n : ℕ, ∃ e : Fin n → 𝒵.evolution.stateSpace A, 𝒵.TensorSumInPreparedSubspace A e ∧ ∑ i,
      inner ℂ (e i) x • e i = x := by
  obtain ⟨n, e, _, he, h⟩ := 𝒵.exists_orthonormal_tensorSum_mem A x hx
  exact ⟨n, e, he, h⟩

/-- Conversely, for an orthonormal family satisfying the criterion,
the projector onto its span comes from a Hilbert–Schmidt morphism. -/
theorem fixedByHSProjector_of_orthonormal_tensorSum_mem (A : Obj) (e : I → 𝒵.evolution.stateSpace A)
    (he : Orthonormal ℂ e) (hc : 𝒵.TensorSumInPreparedSubspace A e) (x : 𝒵.evolution.stateSpace A)
    (hx : ∑ i, inner ℂ (e i) x • e i = x) : 𝒵.FixedByHSProjector A x := by
  classical
  obtain ⟨a, ha⟩ := (𝒵.tensorSum_mem_iff A e).mp hc
  have hd : bordisms.dagger partitionFunction a = a := by
    apply (𝒵.presentation A A).action_injective
    rw [action_dagger 𝒵.presentation]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left, ha, ha]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_conj_symm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hf (i : I) : (𝒵.presentation A A).action a (e i) = e i := by
    rw [ha]
    simp [orthonormal_iff_ite.mp he]
  have hi : compose partitionFunction identities.traceFolds A A A a a = a := by
    apply (𝒵.presentation A A).action_injective
    rw [action_compose identities.traceFolds 𝒵.presentation]
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply, ha y, map_sum]
    simp only [map_smul, hf]
  refine ⟨regularL partitionFunction identities.traceFolds a, regularL_isProjector partitionFunction
    identities.traceFolds hd hi, ⟨a, rfl⟩, ?_⟩
  change lift 𝒵.presentation (regularL_inBicommutant partitionFunction identities.traceFolds a) x = x
  rw [lift_regular, ha, hx]

/-- Tensor products of two finite rank-one expansions act by the product
expansion on pure vectors. -/
theorem sum_pure_expansion (A B : Obj) (e : I → 𝒵.evolution.stateSpace A) (f : J → 𝒵.evolution.stateSpace B)
    (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace B) :
    𝒵.gradedTensor.pure A B (∑ i, inner ℂ (e i) x • e i) (∑ j, inner ℂ (f j) y • f j) =
      ∑ ij : I × J, inner ℂ (𝒵.gradedTensor.pure A B (e ij.1) (f ij.2)) (𝒵.gradedTensor.pure A B x y) •
        𝒵.gradedTensor.pure A B (e ij.1) (f ij.2) := by
  rw [Fintype.sum_prod_type]
  simp only [map_sum, sum_apply, map_smul, smul_apply, 𝒵.gradedTensor.pure_inner,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- For the family (eᵢ ⊗ fⱼ) use the tensor product of the two
Hilbert–Schmidt morphisms. It suffices to check the action on pure tensors. -/
theorem tensorSum_mem_pure (A B : Obj) (e : I → 𝒵.evolution.stateSpace A) (f : J → 𝒵.evolution.stateSpace B)
    (he : 𝒵.TensorSumInPreparedSubspace A e) (hf : 𝒵.TensorSumInPreparedSubspace B f) :
    𝒵.TensorSumInPreparedSubspace (disjointUnion.obj A B) (fun ij : I × J => 𝒵.gradedTensor.pure A B (e ij.1)
      (f ij.2)) := by
  obtain ⟨a, ha⟩ := (𝒵.tensorSum_mem_iff A e).mp he
  obtain ⟨b, hb⟩ := (𝒵.tensorSum_mem_iff B f).mp hf
  apply (𝒵.tensorSum_mem_iff _ _).mpr
  refine ⟨disjointUnion.tensor partitionFunction A A B B a b, ?_⟩
  let v (ij : I × J) := 𝒵.gradedTensor.pure A B (e ij.1) (f ij.2)
  let T := ∑ ij, (innerSL ℂ (v ij)).smulRight (v ij)
  have hT (x : 𝒵.evolution.stateSpace (disjointUnion.obj A B)) : T x = ∑ ij, inner ℂ (v ij) x • v ij := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
  have ht : (𝒵.presentation (disjointUnion.obj A B) (disjointUnion.obj A B)).action (disjointUnion.tensor
    partitionFunction A A B B a b) = T := by
    apply 𝒵.gradedTensor.toFactorization.ext_on_pure
    intro x y
    rw [𝒵.gradedTensor.toFactorization.action_tensor 𝒵.presentation, ha, hb, hT]
    exact 𝒵.sum_pure_expansion A B e f x y
  rw [ht]
  exact hT

end Wormholes.TracePairingData.Realization
