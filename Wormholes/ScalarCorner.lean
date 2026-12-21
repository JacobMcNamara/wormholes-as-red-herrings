module

public import Wormholes.Projectors

/-!
# A scalar-square criterion for scalar corners

If every self-adjoint arrow supported on a projection has scalar square, then
the whole supported corner consists of scalar multiples of the projection.
Squaring the sum with the projection proves the self-adjoint case; the real
and imaginary self-adjoint parts then prove the general case.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A : Obj}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- An arrow lies in the corner supported on `p` on both sides. -/
def Supported (leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A A) : Prop :=
  (∀ X x, leftFamily₁ X (leftFamily₂ X x) = leftFamily₂ X x) ∧ (∀ X x, leftFamily₂ X (leftFamily₁ X x) =
    leftFamily₂ X x)

namespace Supported

variable {leftFamily₁ leftFamily₂ leftFamily₃ : bordisms.LeftFamily partitionFunction A A}

theorem add (hf : Supported leftFamily₁ leftFamily₂) (hg : Supported leftFamily₁ leftFamily₃) :
    Supported leftFamily₁ (leftFamily₂ + leftFamily₃) := by
  constructor
  · intro X x
    simp only [Pi.add_apply, add_apply, map_add, hf.1, hg.1]
  · intro X x
    simp only [Pi.add_apply, add_apply, hf.2, hg.2]

theorem sub (hf : Supported leftFamily₁ leftFamily₂) (hg : Supported leftFamily₁ leftFamily₃) :
    Supported leftFamily₁ (leftFamily₂ - leftFamily₃) := by
  constructor
  · intro X x
    simp only [Pi.sub_apply, sub_apply, map_sub, hf.1, hg.1]
  · intro X x
    simp only [Pi.sub_apply, sub_apply, hf.2, hg.2]

theorem smul (hf : Supported leftFamily₁ leftFamily₂) (c : ℂ) : Supported leftFamily₁ (c • leftFamily₂) := by
  constructor
  · intro X x
    simp only [Pi.smul_apply, smul_apply, map_smul, hf.1]
  · intro X x
    simp only [Pi.smul_apply, smul_apply, hf.2]

/-- Taking adjoints preserves support on a self-adjoint projection. -/
theorem adjoint (hf : Supported leftFamily₁ leftFamily₂) (hp : IsProjector partitionFunction traceFolds
    leftFamily₁) :
    Supported leftFamily₁ (leftFamilyAdjoint partitionFunction leftFamily₂) := by
  constructor
  · intro X x
    have e : (leftFamily₂ X).comp (leftFamily₁ X) = leftFamily₂ X := ContinuousLinearMap.ext (hf.2 X)
    have a := congrArg ContinuousLinearMap.adjoint e
    rw [ContinuousLinearMap.adjoint_comp, hp.self] at a
    exact DFunLike.congr_fun a x
  · intro X x
    have e : (leftFamily₁ X).comp (leftFamily₂ X) = leftFamily₂ X := ContinuousLinearMap.ext (hf.1 X)
    have a := congrArg ContinuousLinearMap.adjoint e
    rw [ContinuousLinearMap.adjoint_comp, hp.self] at a
    exact DFunLike.congr_fun a x

end Supported

variable (partitionFunction traceFolds)

/-- The scalar-square hypothesis already makes every self-adjoint supported
arrow scalar, by comparing the squares of `f` and `f + p`. -/
theorem selfadjoint_scalar_of_square_scalar {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁)
    (hsq : ∀ leftFamily₂ : bordisms.LeftFamily partitionFunction A A, InBicommutant partitionFunction
      traceFolds leftFamily₂ → Supported leftFamily₁ leftFamily₂ →
      (∀ X, (leftFamily₂ X).adjoint = leftFamily₂ X) →
        ∃ c : ℂ, ∀ X x, leftFamily₂ X (leftFamily₂ X x) = c • leftFamily₁ X x)
    (leftFamily₂ : bordisms.LeftFamily partitionFunction A A) (hf : InBicommutant partitionFunction traceFolds
      leftFamily₂) (hs : Supported leftFamily₁ leftFamily₂)
    (hself : ∀ X, (leftFamily₂ X).adjoint = leftFamily₂ X) : ∃ c : ℂ, leftFamily₂ = c • leftFamily₁ := by
  obtain ⟨a, ha⟩ := hsq leftFamily₂ hf hs hself
  have hsp : Supported leftFamily₁ leftFamily₁ := ⟨hp.idem, hp.idem⟩
  have hsum : ∀ X, ((leftFamily₂ + leftFamily₁) X).adjoint = (leftFamily₂ + leftFamily₁) X := by
    intro X
    simp only [Pi.add_apply, map_add, hself X, hp.self X]
  obtain ⟨b, hb⟩ := hsq (leftFamily₂ + leftFamily₁) (inBicommutant_add partitionFunction traceFolds hf hp.mem)
    (hs.add hsp) hsum
  refine ⟨(b - a - 1) / 2, ?_⟩
  funext X
  apply ContinuousLinearMap.ext
  intro x
  have H := hb X x
  simp only [Pi.add_apply, add_apply, map_add, ha X x, hs.1 X x, hs.2 X x,
    hp.idem X x] at H
  change leftFamily₂ X x = ((b - a - 1) / 2) • leftFamily₁ X x
  linear_combination (norm := module) (1 / 2 : ℂ) • H

/-- If all self-adjoint elements of a supported corner have scalar squares,
then every arrow in that corner is scalar. -/
theorem scalar_of_square_scalar {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁)
    (hsq : ∀ leftFamily₂ : bordisms.LeftFamily partitionFunction A A, InBicommutant partitionFunction
      traceFolds leftFamily₂ → Supported leftFamily₁ leftFamily₂ →
      (∀ X, (leftFamily₂ X).adjoint = leftFamily₂ X) →
        ∃ c : ℂ, ∀ X x, leftFamily₂ X (leftFamily₂ X x) = c • leftFamily₁ X x)
    (leftFamily₂ : bordisms.LeftFamily partitionFunction A A) (hf : InBicommutant partitionFunction traceFolds
      leftFamily₂) (hs : Supported leftFamily₁ leftFamily₂) :
    ∃ c : ℂ, leftFamily₂ = c • leftFamily₁ := by
  let fa := leftFamilyAdjoint partitionFunction leftFamily₂
  have hfa : InBicommutant partitionFunction traceFolds fa := inBicommutant_adjoint partitionFunction
    traceFolds hf
  have hsa : Supported leftFamily₁ fa := hs.adjoint hp
  have hre : ∀ X, ((leftFamily₂ + fa) X).adjoint = (leftFamily₂ + fa) X := by
    intro X
    simp only [Pi.add_apply, map_add, fa, leftFamilyAdjoint,
      ContinuousLinearMap.adjoint_adjoint]
    exact add_comm _ _
  have him : ∀ X, ((Complex.I • (leftFamily₂ - fa)) X).adjoint = (Complex.I • (leftFamily₂ - fa)) X := by
    intro X
    simp only [Pi.smul_apply, Pi.sub_apply, map_smulₛₗ, map_sub, fa, leftFamilyAdjoint,
      ContinuousLinearMap.adjoint_adjoint]
    simp only [Complex.conj_I]
    module
  obtain ⟨a, ha⟩ := selfadjoint_scalar_of_square_scalar partitionFunction traceFolds hp hsq (leftFamily₂ + fa)
    (inBicommutant_add partitionFunction traceFolds hf hfa) (hs.add hsa) hre
  obtain ⟨b, hb⟩ := selfadjoint_scalar_of_square_scalar partitionFunction traceFolds hp hsq (Complex.I •
    (leftFamily₂ - fa))
    (inBicommutant_smul partitionFunction traceFolds Complex.I ((vNHom partitionFunction traceFolds A
      A).sub_mem hf hfa))
    ((hs.sub hsa).smul Complex.I) him
  refine ⟨(a - Complex.I * b) / 2, ?_⟩
  calc
    leftFamily₂ = (1 / 2 : ℂ) • ((leftFamily₂ + fa) - Complex.I • (Complex.I • (leftFamily₂ - fa))) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      module
    _ = ((a - Complex.I * b) / 2) • leftFamily₁ := by
      rw [ha, hb]
      module

end Wormholes.TracePairingData
