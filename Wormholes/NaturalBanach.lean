module

public import Wormholes.SectorTests

/-!
# The Banach space of bounded natural transformations

Uniformly bounded natural families form a closed complex submodule of the
operator-valued `lp` space at exponent infinity. The component at ∅ may be any scalar. A unitary comparison supplies a nonzero
element, so the space is nontrivial even when the two realizations live
in different universes.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)

/-- Bounded natural transformations, with no normalization at ∅. -/
def naturalSubmodule :
    Submodule ℂ (lp (fun A => 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A) (⊤ : ENNReal)) where
  carrier := {T | ∀ A B (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A),
    T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x)}
  zero_mem' := by simp
  add_mem' := by
    intro T V hT hV A B f x
    change (T B + V B) (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f ((T A + V A) x)
    simp only [add_apply, map_add, hT A B f x, hV A B f x]
  smul_mem' := by
    intro c T hT A B f x
    change (c • T B) (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f ((c • T A) x)
    simp only [smul_apply, map_smul, hT A B f x]

/-- The normed vector space of uniformly bounded natural transformations. -/
abbrev NatSpace := ↥(𝒵₁.naturalSubmodule 𝒵₂)

@[simp]
theorem mem_naturalSubmodule
    (T : lp (fun A => 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A) (⊤ : ENNReal)) :
    T ∈ 𝒵₁.naturalSubmodule 𝒵₂ ↔
      ∀ A B (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A), T B (𝒵₁.evolution.op f x) =
        𝒵₂.evolution.op f (T A x) :=
  Iff.rfl

/-- Naturality is closed in the uniform operator norm. -/
theorem isClosed_naturalSubmodule :
    IsClosed (𝒵₁.naturalSubmodule 𝒵₂ :
      Set (lp (fun A => 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A) (⊤ : ENNReal))) := by
  change IsClosed {T : lp (fun A => 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A) (⊤ : ENNReal) |
    ∀ A B (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A), T B (𝒵₁.evolution.op f x) =
      𝒵₂.evolution.op f (T A x)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun B =>
    isClosed_iInter fun f => isClosed_iInter fun x => ?_
  have hc (A : Obj) : Continuous
      (fun T : lp (fun A => 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A) (⊤ : ENNReal) => T A) :=
    (lp.evalCLM ℂ _ (⊤ : ENNReal) A).continuous
  exact isClosed_eq ((hc B).clm_apply continuous_const)
    ((𝒵₂.evolution.op f).continuous.comp ((hc A).clm_apply continuous_const))

instance natSpace_completeSpace : CompleteSpace (𝒵₁.NatSpace 𝒵₂) :=
  (𝒵₁.isClosed_naturalSubmodule 𝒵₂).completeSpace_coe

/-- Each coordinate operator is bounded by the norm of the natural family. -/
theorem nat_norm_apply_le (T : 𝒵₁.NatSpace 𝒵₂) (A : Obj) : ‖T.val A‖ ≤ ‖T‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero T.val A

/-- A unitary comparison defines a uniformly bounded natural transformation. -/
def natOfComparison (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) : 𝒵₁.NatSpace 𝒵₂ := by
  refine ⟨⟨fun A => (u.app A).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩,
    u.natural⟩
  apply memℓp_infty
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact (u.app A).toLinearIsometry.norm_toContinuousLinearMap_le

@[simp]
theorem natOfComparison_apply (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.natOfComparison 𝒵₂ u).val A x = u.app A x := rfl

instance natSpace_nontrivial : Nontrivial (𝒵₁.NatSpace 𝒵₂) := by
  obtain ⟨u⟩ := 𝒵₁.unitaryIntertwiner_exists 𝒵₂
  refine ⟨⟨𝒵₁.natOfComparison 𝒵₂ u, 0, ?_⟩⟩
  intro he
  have hv := congrArg (fun T : 𝒵₁.NatSpace 𝒵₂ => T.val spatial.empty 𝒵₁.evolution.one) he
  change u.app spatial.empty 𝒵₁.evolution.one = 0 at hv
  rw [u.preservesUnit] at hv
  have hn := 𝒵₂.evolution.norm_one
  rw [hv, norm_zero] at hn
  norm_num at hn

end Realization
end Wormholes.TracePairingData
