module

public import Wormholes.CollarSeparability
public import Wormholes.SpatialLimit
public import Wormholes.TFDExpansion

/-!
# The thermal trace on universal preparations

The squared norm of the component of a half-cylinder that sews through
the empty boundary is the diagonal sum of the universal cylinder on
every orthonormal basis. No countability restriction on that basis is used.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (spatial :
    bordisms.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)
  {ι : Type*}

/-- For each completed endomorphism, Parseval computes the Hilbert–Schmidt
norm of its action on preparations by projection onto the μ = ∅ sector. -/
theorem preparation_norm_sq_hasSum {A : Obj} (k : bordisms.HSHom partitionFunction A A)
    (e : HilbertBasis ι ℂ (bordisms.HSHom partitionFunction spatial.empty A)) :
    HasSum (fun i => ‖compose partitionFunction traceFolds spatial.empty A A k (e i)‖ ^ 2)
      (‖(throughEmpty spatial partitionFunction traceFolds A A).toContinuousLinearMap.adjoint k‖ ^ 2) := by
  let p : HilbertPair (bordisms.HSHom partitionFunction spatial.empty A)
    (bordisms.HSHom partitionFunction A spatial.empty)
      (HilbertTensor (bordisms.HSHom partitionFunction spatial.empty A)
        (bordisms.HSHom partitionFunction A spatial.empty)) :=
    ⟨HilbertTensor.pure, HilbertTensor.pure_inner, HilbertTensor.pure_dense⟩
  exact p.tfd_norm_sq (bordisms.dagger partitionFunction) (compose partitionFunction traceFolds spatial.empty
    A A k) e _
    (fun x y => (throughEmpty_coefficient spatial partitionFunction traceFolds k x y).symm)

/-- The trace on universal preparations, defined independently of a basis. -/
def universalTrace (A : Obj) (β : ℝ) : ℝ :=
  ‖(throughEmpty spatial partitionFunction traceFolds A A).toContinuousLinearMap.adjoint (bordisms.ket
    partitionFunction (cylinders.cyl A (β/2)))‖ ^ 2

/-- The ordinary complex diagonal sum converges unconditionally to this trace. -/
theorem universalTrace_hasSum (A : Obj) (e : HilbertBasis ι ℂ (partitionFunction.kernel A).Hilbert)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun i => inner ℂ (e i) (spatial.action partitionFunction traceFolds (cylinders.cyl A β) (e i)))
      (universalTrace spatial partitionFunction traceFolds cylinders A β : ℂ) := by
  let b : HilbertBasis ι ℂ (bordisms.HSHom partitionFunction spatial.empty A) :=
    ⟨(spatial.preparationUnitary partitionFunction A).trans e.repr⟩
  have hs := preparation_norm_sq_hasSum spatial partitionFunction traceFolds (bordisms.ket partitionFunction
    (cylinders.cyl A (β/2))) b
  have hc : spatial.action partitionFunction traceFolds (cylinders.cyl A β) =
      (spatial.action partitionFunction traceFolds (cylinders.cyl A (β/2))).adjoint.comp (spatial.action partitionFunction
        traceFolds (cylinders.cyl A (β/2))) := by
    rw [spatial.action_adjoint, cylinders.self A _ (half_pos hβ),
      ← spatial.action_cylinder_add partitionFunction traceFolds cylinders A (half_pos hβ) (half_pos hβ), add_halves]
  refine (hs.mapL Complex.ofRealCLM).congr_fun fun i => ?_
  rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, spatial.action_apply, LinearIsometryEquiv.norm_map, ← RCLike.ofReal_pow]
  rfl

theorem universalTrace_hasSum_re (A : Obj) (e : HilbertBasis ι ℂ (partitionFunction.kernel A).Hilbert)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun i => (inner ℂ (e i) (spatial.action partitionFunction traceFolds (cylinders.cyl A β) (e i))).re)
      (universalTrace spatial partitionFunction traceFolds cylinders A β) :=
  (universalTrace_hasSum spatial partitionFunction traceFolds cylinders A e hβ).mapL Complex.reCLM

/-- The closed thermal amplitude is the full squared norm before projection. -/
theorem closed_cylinder_norm_sq (A : Obj) {β : ℝ} (hβ : 0 < β) :
    partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A β)) = (↑(‖bordisms.ket partitionFunction
      (cylinders.cyl A (β/2))‖ ^ 2) : ℂ) := by
  have h := cylinder_overlap partitionFunction cylinders A (half_pos hβ) (half_pos hβ)
  rw [add_halves, ← PositiveKernel.inner_ket, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  exact h.symm

end Wormholes.TracePairingData
