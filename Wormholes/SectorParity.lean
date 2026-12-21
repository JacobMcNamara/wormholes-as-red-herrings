module

public import Wormholes.ParityRecovery
public import Wormholes.Schur
public import Wormholes.QFTOnImages

/-!
# Parity is constant on each simple summand

If geometric endomorphisms converge strongly to parity, compressing them
to a minimal projection gives scalar operators by Schur's lemma. Their
strong limit is scalar on that summand as well. Since parity is an
involution, the scalar is either `+1` or `-1`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes

private theorem scalar_of_compressed_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P J : H →L[ℂ] H) (T : ℝ → H →L[ℂ] H)
    (hJ : ∀ x, P x = x → P (J x) = J x)
    (hT : ∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 (J x)))
    (hscalar : ∀ t, ∃ c : ℂ, ∀ x, P x = x → P (T t x) = c • x) :
    ∃ c : ℂ, ∀ x, P x = x → J x = c • x := by
  by_cases hz : ∀ x, P x = x → x = 0
  · exact ⟨1, fun x hx => by rw [hz x hx, map_zero, smul_zero]⟩
  push Not at hz
  obtain ⟨x, hx, hx0⟩ := hz
  choose c hc using hscalar
  have hden : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx0
  let a : ℂ := inner ℂ x (J x) / inner ℂ x x
  have hlim : Tendsto c (𝓝[>] 0) (𝓝 a) := by
    have h := ((tendsto_const_nhds (x := x)).inner
      (P.continuous.continuousAt.tendsto.comp (hT x))).div_const (inner ℂ x x)
    rw [hJ x hx] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      change inner ℂ x (P (T t x)) / inner ℂ x x = c t
      rw [hc t x hx, inner_smul_right, mul_div_cancel_right₀ _ hden]
  refine ⟨a, fun y hy => ?_⟩
  have h := P.continuous.continuousAt.tendsto.comp (hT y)
  rw [hJ y hy] at h
  apply tendsto_nhds_unique h
  exact (hlim.smul tendsto_const_nhds).congr'
    (Eventually.of_forall fun t => (hc t y hy).symm)

namespace TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

/-- Parity commutes with every lifted regular double-commutant arrow,
because it commutes with all Euclidean evolution operators. -/
theorem parity_extended_commute {A B : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction identities.traceFolds leftFamily₁) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.gradedTensor.grade B).parity (𝒵.extended hT x) =
      𝒵.extended hT ((𝒵.gradedTensor.grade A).parity x) := by
  let η := fun A => (𝒵.gradedTensor.grade A).parity.toContinuousLinearEquiv.toContinuousLinearMap
  have he := (𝒵.natural_iff 𝒵 η).mp (fun A B f =>
    ContinuousLinearMap.ext (𝒵.gradedTensor.even_op f)) A B leftFamily₁ hT
  exact DFunLike.congr_fun he x

/-- A compressed geometric operator is scalar on a minimal summand. -/
theorem compressed_op_scalar {A : Obj} {leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction identities.traceFolds leftFamily₂) (f : bordisms.Hom A A) :
    ∃ c : ℂ, ∀ x, 𝒵.extended hp.1.mem x = x →
      𝒵.extended hp.1.mem (𝒵.evolution.op f x) = c • x := by
  let q := fun B => (leftFamily₂ B).comp ((regularL partitionFunction identities.traceFolds (bordisms.ket
    partitionFunction f) B).comp (leftFamily₂ B))
  have hq : InBicommutant partitionFunction identities.traceFolds q :=
    inBicommutant_comp partitionFunction identities.traceFolds
      (inBicommutant_comp partitionFunction identities.traceFolds hp.1.mem (regularL_inBicommutant
        partitionFunction identities.traceFolds (bordisms.ket partitionFunction f)))
      hp.1.mem
  have hs : Supported leftFamily₂ q := by
    constructor
    · intro B x
      exact hp.1.idem B _
    · intro B x
      change leftFamily₂ B (regularL partitionFunction identities.traceFolds (bordisms.ket partitionFunction
        f) B (leftFamily₂ B (leftFamily₂ B x))) = _
      rw [hp.1.idem]
      rfl
  obtain ⟨c, hc⟩ := minimal_corner_scalar partitionFunction identities.traceFolds cylinders hp hq hs
  have he := (EuclideanEvolution.lift_eq_iff 𝒵.presentation hq
    (inBicommutant_smul partitionFunction identities.traceFolds c hp.1.mem)).mpr hc
  change EuclideanEvolution.lift 𝒵.presentation
      (inBicommutant_comp partitionFunction identities.traceFolds
        (inBicommutant_comp partitionFunction identities.traceFolds hp.1.mem (regularL_inBicommutant
          partitionFunction identities.traceFolds (bordisms.ket partitionFunction f)))
        hp.1.mem) = _ at he
  rw [EuclideanEvolution.lift_comp 𝒵.presentation
      (inBicommutant_comp partitionFunction identities.traceFolds hp.1.mem (regularL_inBicommutant
        partitionFunction identities.traceFolds (bordisms.ket partitionFunction f)))
      hp.1.mem,
    EuclideanEvolution.lift_comp 𝒵.presentation hp.1.mem (regularL_inBicommutant partitionFunction
      identities.traceFolds (bordisms.ket partitionFunction f)),
    EuclideanEvolution.lift_bordism identities.traceFolds 𝒵.presentation f,
    EuclideanEvolution.lift_smul 𝒵.presentation c hp.1.mem] at he
  refine ⟨c, fun x hx => ?_⟩
  have hv := DFunLike.congr_fun he x
  change 𝒵.extended hp.1.mem (𝒵.evolution.op f (𝒵.extended hp.1.mem x)) =
    c • 𝒵.extended hp.1.mem x at hv
  simpa only [hx] using hv

/-- Strong geometric recovery of parity forces each minimal summand to
have a single parity. The limit is the only additional hypothesis. -/
theorem minimalProjector_homogeneous_of_parity_limit {A : Obj} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction identities.traceFolds leftFamily₂)
    (hτ : ∃ τ : ℝ → bordisms.Hom A A, ∀ x : 𝒵.evolution.stateSpace A,
      Tendsto (fun t => 𝒵.evolution.op (τ t) x) (𝓝[>] 0) (𝓝 ((𝒵.gradedTensor.grade A).parity x))) :
    ∃ b : Bool, ∀ x, 𝒵.extended hp.1.mem x = x →
      (𝒵.gradedTensor.grade A).Homogeneous b x := by
  obtain ⟨τ, hτ⟩ := hτ
  let P := 𝒵.extended hp.1.mem
  let J := (𝒵.gradedTensor.grade A).parity.toContinuousLinearEquiv.toContinuousLinearMap
  have hJ : ∀ x, P x = x → P (J x) = J x := by
    intro x hx
    change 𝒵.extended hp.1.mem ((𝒵.gradedTensor.grade A).parity x) = (𝒵.gradedTensor.grade A).parity x
    rw [← 𝒵.parity_extended_commute hp.1.mem, hx]
  obtain ⟨c, hc⟩ := scalar_of_compressed_limit P J (fun t => 𝒵.evolution.op (τ t))
    hJ hτ (fun t => 𝒵.compressed_op_scalar hp (τ t))
  by_cases hz : ∀ x, P x = x → x = 0
  · exact ⟨false, fun x hx => by rw [hz x hx]; exact (𝒵.gradedTensor.grade A).homogeneous_zero false⟩
  push Not at hz
  obtain ⟨x, hx, hx0⟩ := hz
  have hsq : c * c = 1 := by
    apply smul_left_injective ℂ hx0
    calc
      (c * c) • x = J (J x) := by rw [hc x hx, map_smul, hc x hx, smul_smul]
      _ = x := (𝒵.gradedTensor.grade A).involutive x
      _ = (1 : ℂ) • x := (one_smul ℂ x).symm
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · refine ⟨false, fun y hy => ?_⟩
    change J y = y
    rw [hc y hy, h, one_smul]
  · refine ⟨true, fun y hy => ?_⟩
    change J y = -y
    rw [hc y hy, h, neg_one_smul]

/-- The same conclusion for a simple object of the projection category. -/
theorem sector_homogeneous_of_parity_limit
    (Y : ProjectorImage bordisms partitionFunction identities.traceFolds) (hY : Y.IsMinimal)
    (hτ : ∃ τ : ℝ → bordisms.Hom Y.obj Y.obj, ∀ x : 𝒵.evolution.stateSpace Y.obj,
      Tendsto (fun t => 𝒵.evolution.op (τ t) x) (𝓝[>] 0) (𝓝 ((𝒵.gradedTensor.grade Y.obj).parity x))) :
    ∃ b : Bool, ∀ x : EuclideanEvolution.imageHilbert 𝒵.presentation Y,
      (𝒵.gradedTensor.grade Y.obj).Homogeneous b (x : 𝒵.evolution.stateSpace Y.obj) := by
  obtain ⟨b, hb⟩ := 𝒵.minimalProjector_homogeneous_of_parity_limit hY hτ
  exact ⟨b, fun x => hb x (projSpace_fixed _ x)⟩

/-- Every minimal summand has a single parity. Parity is recovered from
Euclidean evolution operators by `Realization.parity_strong`. -/
theorem minimalProjector_homogeneous {A : Obj} {leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction identities.traceFolds leftFamily₂) :
    ∃ b : Bool, ∀ x, 𝒵.extended hp.1.mem x = x →
      (𝒵.gradedTensor.grade A).Homogeneous b x :=
  𝒵.minimalProjector_homogeneous_of_parity_limit hp ⟨identities.parityBordism A, 𝒵.parity_strong A⟩

/-- An simple object is realized entirely in one of the two parity eigenspaces. -/
theorem sector_homogeneous
    (Y : ProjectorImage bordisms partitionFunction identities.traceFolds) (hY : Y.IsMinimal) :
    ∃ b : Bool, ∀ x : EuclideanEvolution.imageHilbert 𝒵.presentation Y,
      (𝒵.gradedTensor.grade Y.obj).Homogeneous b (x : 𝒵.evolution.stateSpace Y.obj) :=
  𝒵.sector_homogeneous_of_parity_limit Y hY
    ⟨identities.parityBordism Y.obj, 𝒵.parity_strong Y.obj⟩

end TracePairingData.Realization
end Wormholes
