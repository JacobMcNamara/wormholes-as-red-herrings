module

public import Wormholes.InvariantSubspace
public import Wormholes.KernelEmbedding

/-!
# Invariants as intertwiners out of the tensor unit

For an arbitrary family of bounded complex-linear operators, a vector is fixed
exactly when its scalar preparation map intertwines the trivial action on `ℂ`.
This gives a linear isometry equivalence between the fixed subspace and the
actual subspace of intertwining continuous linear maps.

For a kernel realization, the missing converse in Theorem 1.1(c) can therefore
be stated as surjectivity on this space of intertwiners. The final theorem below
is an equivalence of two formulations of that missing condition, **not** a
proof of the condition. Full Doplicher–Roberts reconstruction is not assumed
or established in this file.
-/

@[expose] public noncomputable section

namespace Wormholes

section Normed

variable {SymmetryIndex I H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The continuous scalar preparation `z ↦ z • v`. -/
def scalarPreparation (v : H) : ℂ →L[ℂ] H :=
  ContinuousLinearMap.toSpanSingleton ℂ v

@[simp]
theorem scalarPreparation_apply (v : H) (z : ℂ) : scalarPreparation v z = z • v := rfl

@[simp]
theorem norm_scalarPreparation (v : H) : ‖scalarPreparation v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_toSpanSingleton v

/-- An actual subspace of bounded operators from the trivial scalar representation. -/
def trivialIntertwinerSubspace (ρ : SymmetryIndex → H →L[ℂ] H) : Submodule ℂ (ℂ →L[ℂ] H) where
  carrier := {T | ∀ g, (ρ g).comp T = T}
  zero_mem' := by simp
  add_mem' hT hS := by
    intro g
    simp only [ContinuousLinearMap.comp_add, hT g, hS g]
  smul_mem' a T hT := by
    intro g
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun S : ℂ →L[ℂ] H => S z) (hT g)
    simpa using congrArg (fun v : H => a • v) hz

@[simp]
theorem mem_trivialIntertwinerSubspace_iff (ρ : SymmetryIndex → H →L[ℂ] H)
    (T : ℂ →L[ℂ] H) :
    T ∈ trivialIntertwinerSubspace ρ ↔ ∀ g, (ρ g).comp T = T := Iff.rfl

/-- Fixed vectors are exactly the scalar maps intertwining every symmetry operator. -/
theorem scalarPreparation_intertwines_iff (ρ : SymmetryIndex → H →L[ℂ] H) (v : H) :
    scalarPreparation v ∈ trivialIntertwinerSubspace ρ ↔ v ∈ fixedSubspace ρ := by
  rw [mem_trivialIntertwinerSubspace_iff, mem_fixedSubspace_iff]
  constructor
  · intro h g
    simpa using congrArg (fun T : ℂ →L[ℂ] H => T 1) (h g)
  · intro h g
    apply ContinuousLinearMap.ext
    intro z
    simp [h g]

/-- Evaluation at `1` of an intertwiner is an invariant vector. -/
theorem intertwiner_eval_one_fixed (ρ : SymmetryIndex → H →L[ℂ] H)
    (T : trivialIntertwinerSubspace ρ) : (T : ℂ →L[ℂ] H) 1 ∈ fixedSubspace ρ := by
  apply (mem_fixedSubspace_iff _ _).mpr
  intro g
  exact congrArg (fun S : ℂ →L[ℂ] H => S 1) (T.property g)

/-- Fixed vectors and intertwiners from the trivial scalar representation are
linearly isometric; the inverse is evaluation at `1`. -/
def fixedVectorIntertwinerEquiv (ρ : SymmetryIndex → H →L[ℂ] H) :
    fixedSubspace ρ ≃ₗᵢ[ℂ] trivialIntertwinerSubspace ρ where
  toFun v := ⟨scalarPreparation (v : H),
    (scalarPreparation_intertwines_iff ρ (v : H)).mpr v.property⟩
  invFun T := ⟨(T : ℂ →L[ℂ] H) 1, intertwiner_eval_one_fixed ρ T⟩
  left_inv v := by ext; simp
  right_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    simpa using ((T : ℂ →L[ℂ] H).map_smul z (1 : ℂ)).symm
  map_add' v w := by ext; simp [smul_add]
  map_smul' a v := by ext; simp [smul_smul, mul_comm]
  norm_map' v := norm_scalarPreparation (v : H)

@[simp]
theorem fixedVectorIntertwinerEquiv_apply (ρ : SymmetryIndex → H →L[ℂ] H)
    (v : fixedSubspace ρ) (z : ℂ) :
    (fixedVectorIntertwinerEquiv ρ v : ℂ →L[ℂ] H) z = z • (v : H) := rfl

section Fullness

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Explicit fullness condition on maps from the trivial scalar object: every
intertwining bounded map `ℂ → H` factors through `U`. This is an open condition
in the reconstruction application, not an additional assumption of the paper. -/
def FullOnInvariantScalars (ρ : SymmetryIndex → H →L[ℂ] H) (U : E →L[ℂ] H) : Prop :=
  ∀ T : ℂ →L[ℂ] H, T ∈ trivialIntertwinerSubspace ρ →
    ∃ S : ℂ →L[ℂ] E, U.comp S = T

/-- Fullness on scalar intertwiners is exactly the inclusion of all fixed
vectors in the range. In particular, it must not be silently used as a proved
form of the invariant-state completeness assertion. -/
theorem fullOnInvariantScalars_iff (ρ : SymmetryIndex → H →L[ℂ] H) (U : E →L[ℂ] H) :
    FullOnInvariantScalars ρ U ↔ fixedSubspace ρ ≤ U.toLinearMap.range := by
  constructor
  · intro h v hv
    obtain ⟨S, hS⟩ := h (scalarPreparation v)
      ((scalarPreparation_intertwines_iff ρ v).mpr hv)
    refine ⟨S 1, ?_⟩
    simpa using congrArg (fun T : ℂ →L[ℂ] H => T 1) hS
  · intro h T hT
    obtain ⟨x, hx⟩ := h (intertwiner_eval_one_fixed ρ ⟨T, hT⟩)
    change U x = T 1 at hx
    refine ⟨scalarPreparation x, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    change U (z • x) = T z
    rw [map_smul, hx]
    simpa using (T.map_smul z (1 : ℂ)).symm

end Fullness

end Normed

section KernelRealization

variable {SymmetryIndex I H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact reduction of the reverse inclusion in part (c) to fullness on maps
from the scalar object for the canonical kernel realization. -/
theorem fixedSubspace_le_preparedSubspace_iff_fullness
    (ρ : SymmetryIndex → H →L[ℂ] H) (K : PositiveKernel I) (p : I → H)
    (hgram : ∀ i j, inner ℂ (p i) (p j) = K.value i j) :
    fixedSubspace ρ ≤ preparedSubspace p ↔
      FullOnInvariantScalars ρ (realizationEmbedding K p hgram).toContinuousLinearMap := by
  rw [fullOnInvariantScalars_iff]
  exact Iff.of_eq (congrArg (fun S : Submodule ℂ H => fixedSubspace ρ ≤ S)
    (range_realizationEmbedding K p hgram).symm)

/-- Assuming only the elementary fact that preparations are fixed, the desired
equality is equivalent to scalar-intertwiner fullness. Neither side is asserted
unconditionally here; the missing fullness is precisely where categorical
reconstruction is needed. -/
theorem preparedSubspace_eq_fixedSubspace_iff_fullness
    (ρ : SymmetryIndex → H →L[ℂ] H) (K : PositiveKernel I) (p : I → H)
    (hgram : ∀ i j, inner ℂ (p i) (p j) = K.value i j)
    (hfixed : ∀ g i, ρ g (p i) = p i) :
    preparedSubspace p = fixedSubspace ρ ↔
      FullOnInvariantScalars ρ (realizationEmbedding K p hgram).toContinuousLinearMap := by
  rw [← fixedSubspace_le_preparedSubspace_iff_fullness ρ K p hgram]
  exact ⟨fun h => h.ge, fun h => le_antisymm
    (preparedSubspace_le_fixedSubspace ρ p hfixed) h⟩

end KernelRealization

end Wormholes
