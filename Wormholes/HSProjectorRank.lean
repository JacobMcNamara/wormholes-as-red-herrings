module

public import Wormholes.FiniteImage
public import Wormholes.QFTOnImages

/-!
# For a projector P, ‖P‖₂² is the rank of 𝒵(P)

We have a QFT with partition function ζ. Let P ∈ 𝒜_A be
Hilbert–Schmidt. Its induced operator on ℋ̃_A has finite-dimensional
image. The trace pairing on ℋ_{A ⊔ Ā} computes its rank.
This identifies d_μ with dim 𝒵(μ) for the sector μ = im(P) when P
is minimal, as required in (9.9).
-/

@[expose] public noncomputable section

namespace Wormholes

private theorem antiunitary_inner
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : H ≃ₗᵢ⋆[ℂ] K) (x y : H) : inner ℂ (J x) (J y) = inner ℂ y x := by
  rw [← inner_conj_symm y x]
  simp [inner_eq_sum_norm_sq_div_four, ← J.norm_map, map_smulₛₗ, sub_eq_add_neg]
  rw [map_ofNat]
  ring

private theorem projector_ket_norm_sq
    {H Hbar E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Hbar] [InnerProductSpace ℂ Hbar]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : H →L[ℂ] H) (hid : T.comp T = T) (hself : T.adjoint = T)
    [FiniteDimensional ℂ (projSpace T)]
    (pure : H → Hbar → E)
    (hpure : ∀ u v y z, inner ℂ (pure u v) (pure y z) = inner ℂ u y * inner ℂ v z)
    (hdense : (Submodule.span ℂ {pure u v | (u : H) (v : Hbar)}).topologicalClosure = ⊤)
    (J : H ≃ₗᵢ⋆[ℂ] Hbar) (k : E)
    (hcoeff : ∀ x y, inner ℂ y (T x) = inner ℂ (pure y (J x)) k) :
    ‖k‖ ^ 2 = (Module.finrank ℂ (projSpace T) : ℝ) := by
  let e := stdOrthonormalBasis ℂ (projSpace T)
  have hdecomp (x : H) :
      T x = ∑ i, inner ℂ (e i : H) x • (e i : H) := by
    have hsum := congrArg (fun z : projSpace T => (z : H))
      (e.sum_repr' (projRetract T hid x))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
      projRetract_apply] at hsum
    have he (i) : inner ℂ (e i : H) (T x) = inner ℂ (e i : H) x := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hself, projSpace_fixed]
    simpa only [he] using hsum.symm
  let w : E := ∑ i, pure (e i : H) (J (e i : H))
  have hk : k = w := by
    apply sub_eq_zero.mp
    apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense).eq_zero_of_inner_right ℂ
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, z, rfl⟩ := hv
      obtain ⟨x, rfl⟩ := J.surjective z
      have H : inner ℂ (pure y (J x)) k = inner ℂ (pure y (J x)) w := by
        rw [← hcoeff, hdecomp x]
        simp only [w, inner_sum, inner_smul_right, hpure, antiunitary_inner]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      simpa only [inner_sub_right, sub_eq_zero] using H
    | zero => simp
    | add v z hv hz ihv ihz => simp only [inner_add_left, ihv, ihz, add_zero]
    | smul a v hv ih => simp only [inner_smul_left, ih, mul_zero]
  have heinner (i) : inner ℂ (e i : H) (e i : H) = 1 := by
    change inner ℂ (e i) (e i) = 1
    simp
  have hinner : inner ℂ k k = (Module.finrank ℂ (projSpace T) : ℂ) := by
    nth_rw 1 [hk]
    simp only [w, sum_inner, ← hcoeff, projSpace_fixed, heinner]
    simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  simp

namespace TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
    {A : Obj}
  (K : ∀ A B, evolution.HomKetData A B)

/-- The squared Hilbert norm of a projection's regular representative is
the complex dimension of its image for any action satisfying the ket identities. -/
theorem hsNormSq_eq_rank {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily)
    {a : bordisms.HSHom partitionFunction A A} (ha : regularL partitionFunction traceFolds a = leftFamily) :
    ‖a‖ ^ 2 = (Module.finrank ℂ (projSpace (lift K hp.mem)) : ℝ) := by
  let _ := finiteDimensional_image_of_hsProjector K hp ha
  have hact : (K A A).action a = lift K hp.mem := by
    subst leftFamily
    exact (lift_regular traceFolds K a).symm
  let X : ProjectorImage bordisms partitionFunction traceFolds := ⟨A, leftFamily, hp⟩
  have hid : (lift K hp.mem).comp (lift K hp.mem) = lift K hp.mem :=
    liftProjector_idem K X
  have hself : (lift K hp.mem).adjoint = lift K hp.mem :=
    liftProjector_adjoint K X
  have H := projector_ket_norm_sq (lift K hp.mem) hid hself
    (K A A).pure (K A A).pure_inner (K A A).pure_dense (K A A).conj
    ((K A A).ketEmbedding a) (fun x y => by
      rw [← hact]
      exact (K A A).action_matrix_coeff a x y)
  simpa only [LinearIsometry.norm_map] using H

end TracePairingData.EuclideanEvolution
end Wormholes
