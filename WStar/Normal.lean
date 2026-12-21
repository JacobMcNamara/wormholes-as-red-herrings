module

public import WStar.Predual
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Normal maps on spaces of operator families

A bounded linear map is normal for the coefficient preduals if its transpose
takes each matrix coefficient into the source predual.  The transpose then
restricts to a bounded preadjoint, whose dual acts continuously on the
weak-star duals and agrees with the original map under evaluation.
-/

@[expose] public noncomputable section

namespace WStar.OperatorPredual

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section Transpose

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The transpose between norm duals. -/
def transpose (L : A →L[ℂ] B) : StrongDual ℂ B →L[ℂ] StrongDual ℂ A :=
  ContinuousLinearMap.precomp ℂ L

@[simp] theorem transpose_apply (L : A →L[ℂ] B) (f : StrongDual ℂ B) (x : A) :
    transpose L f x = f (L x) := rfl

/-- The same transpose, linear and continuous for the weak-star topologies. -/
def weakTranspose (L : A →L[ℂ] B) : WeakDual ℂ B →L[ℂ] WeakDual ℂ A :=
  (PointwiseConvergenceCLM.equivWeakDual ℂ A).toContinuousLinearMap.comp
    ((PointwiseConvergenceCLM.precomp ℂ L).comp
      (PointwiseConvergenceCLM.equivWeakDual ℂ B).symm.toContinuousLinearMap)

@[simp] theorem weakTranspose_apply (L : A →L[ℂ] B) (f : WeakDual ℂ B) (x : A) :
    weakTranspose L f x = f (L x) := rfl

end Transpose

variable {I J : Type*} {H K : I → Type*} {V W : J → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℂ (W j)]
  (E : Submodule ℂ (Family H K)) (F : Submodule ℂ (Family V W))
  (L : E →L[ℂ] F) (h : ∀ j x y, (coefficient F j x y).comp L ∈ space E)

local instance dualNormedFor : NormedAddCommGroup (StrongDual ℂ E) := inferInstance

include h in
/-- The matrix coefficient test extends to the entire norm-closed span. -/
theorem transpose_mem : ∀ f ∈ space F, transpose L f ∈ space E := by
  have hc : IsClosed (space E : Set (StrongDual ℂ E)) :=
    Submodule.isClosed_topologicalClosure _
  have hle : space F ≤ (space E).comap (transpose L).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (hc.preimage (transpose L).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, x, y, rfl⟩
    exact h j x y
  exact fun _ hf => hle hf

/-- Restrict the transpose to the coefficient preduals. -/
def preadjoint : space F →L[ℂ] space E :=
  (transpose L).restrict (transpose_mem E F L h)

@[simp] theorem preadjoint_apply (f : space F) (T : E) :
    (preadjoint E F L h f).val T = f.val (L T) := rfl

theorem preadjoint_norm_le : ‖preadjoint E F L h‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (preadjoint E F L h) (norm_nonneg L)
  intro f
  exact (ContinuousLinearMap.opNorm_comp_le f.val L).trans_eq (mul_comm _ _)

/-- The induced weak-star continuous map on duals of the coefficient preduals. -/
def weakMap : WeakDual ℂ (space E) →L[ℂ] WeakDual ℂ (space F) :=
  weakTranspose (preadjoint E F L h)

@[simp] theorem weakMap_apply (φ : WeakDual ℂ (space E)) (f : space F) :
    weakMap E F L h φ f = φ (preadjoint E F L h f) := rfl

/-- This weak-star map acts by the original operator under evaluation. -/
@[simp] theorem weakMap_evaluate (T : E) :
    weakMap E F L h (StrongDual.toWeakDual (evaluate E T)) =
      StrongDual.toWeakDual (evaluate F (L T)) := rfl

include h in
/-- Any weak-star continuous family remains weak-star continuous after applying L. -/
theorem continuous_evaluate_map {X : Type*} [TopologicalSpace X] {f : X → E}
    (hf : Continuous fun t => StrongDual.toWeakDual (evaluate E (f t))) :
    Continuous fun t => StrongDual.toWeakDual (evaluate F (L (f t))) :=
  (weakMap E F L h).continuous.comp hf

end WStar.OperatorPredual
