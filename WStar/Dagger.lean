module

public import WStar.Normal

/-!
# Weak-star continuity of the dagger

For operators presented on Hilbert families, taking the Hilbert adjoint
exchanges the vectors in every matrix coefficient and conjugates the result.
The conjugated transpose of the dagger therefore restricts to the norm-closed
coefficient preduals.  This proves weak-star continuity under the given
isometric operator presentations.
-/

@[expose] public noncomputable section

namespace WStar.OperatorPredual

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Conjugating a scalar after precomposing with a conjugate-linear map
gives a complex linear functional.  The transpose itself is conjugate-linear. -/
def conjugateTranspose (J : A →L⋆[ℂ] B) : StrongDual ℂ B →L⋆[ℂ] StrongDual ℂ A :=
  ({ toFun := fun ψ => (starL ℂ).toContinuousLinearMap.comp (ψ.comp J)
     map_add' := by
       intro ψ φ
       apply ContinuousLinearMap.ext
       intro x
       exact star_add (ψ (J x)) (φ (J x))
     map_smul' := by
       intro c ψ
       apply ContinuousLinearMap.ext
       intro x
       change star (c * ψ (J x)) = star c * star (ψ (J x))
       rw [star_mul, mul_comm] } : StrongDual ℂ B →ₗ⋆[ℂ] StrongDual ℂ A).mkContinuous
    ‖J‖ (by
      intro ψ
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J) (norm_nonneg ψ))
      intro x
      change ‖star (ψ (J x))‖ ≤ _
      rw [norm_star, mul_comm ‖J‖, mul_assoc]
      exact (ψ.le_opNorm (J x)).trans (mul_le_mul_of_nonneg_left (J.le_opNorm x)
        (norm_nonneg ψ)))

@[simp] theorem conjugateTranspose_apply (J : A →L⋆[ℂ] B) (ψ : StrongDual ℂ B) (x : A) :
    conjugateTranspose J ψ x = star (ψ (J x)) := rfl

variable {I : Type*} {H K : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, CompleteSpace (H i)] [∀ i, CompleteSpace (K i)]
  (E : Submodule ℂ (Family H K)) (F : Submodule ℂ (Family K H))

local instance dualNormedDagger : NormedAddCommGroup (StrongDual ℂ E) := inferInstance

section Operators

variable (D : E →L⋆[ℂ] F)
  (hD : ∀ (T : E) i, (D T).val i = (T.val i).adjoint)

include hD in
/-- The transpose takes each matrix coefficient to the swapped coefficient. -/
theorem conjugateTranspose_coefficient (i : I) (x : K i) (y : H i) :
    conjugateTranspose D (coefficient F i x y) = coefficient E i y x := by
  apply ContinuousLinearMap.ext
  intro T
  rw [conjugateTranspose_apply, coefficient_apply, coefficient_apply, hD]
  exact (inner_conj_symm ((T.val i).adjoint x) y).trans
    ((T.val i).adjoint_inner_left y x)

include hD in
theorem conjugateTranspose_mem : ∀ ψ ∈ space F, conjugateTranspose D ψ ∈ space E := by
  have hc : IsClosed (space E : Set (StrongDual ℂ E)) :=
    Submodule.isClosed_topologicalClosure _
  have hle : space F ≤ (space E).comap (conjugateTranspose D).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _
      (hc.preimage (conjugateTranspose D).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, y, rfl⟩
    change conjugateTranspose D (coefficient F i x y) ∈ space E
    rw [conjugateTranspose_coefficient E F D hD]
    exact (matrixCoeff E i y x).property
  exact fun _ hψ => hle hψ

/-- The conjugate-linear map on coefficient preduals induced by adjoints. -/
def preDagger : space F →L⋆[ℂ] space E :=
  (conjugateTranspose D).restrict (conjugateTranspose_mem E F D hD)

@[simp] theorem preDagger_apply (ψ : space F) (T : E) :
    (preDagger E F D hD ψ).val T = star (ψ.val (D T)) := rfl

include hD in
theorem continuous_evaluate_adjoint {X : Type*} [TopologicalSpace X] {u : X → E}
    (hu : Continuous fun t => StrongDual.toWeakDual (evaluate E (u t))) :
    Continuous fun t => StrongDual.toWeakDual (evaluate F (D (u t))) := by
  apply WeakDual.continuous_of_continuous_eval
  intro ψ
  have hc := (WeakDual.eval_continuous (preDagger E F D hD ψ)).comp hu
  have hs : Continuous fun t => star (star (ψ.val (D (u t)))) := hc.star
  change Continuous (fun t => ψ.val (D (u t)))
  simpa only [star_star] using hs

end Operators

variable (e : A ≃ₗᵢ[ℂ] E) (f : B ≃ₗᵢ[ℂ] F) (J : A →L⋆[ℂ] B)
  (hJ : ∀ (T : A) i, (f (J T)).val i = ((e T).val i).adjoint)

include hJ in
/-- Transport the weak-star continuity theorem through isometric presentations
of the morphism spaces, with the dagger acting by adjoints in each component. -/
theorem continuous_evaluate_dagger {X : Type*} [TopologicalSpace X] {u : X → A}
    (hu : Continuous fun t => StrongDual.toWeakDual (evaluate E (e (u t)))) :
    Continuous fun t => StrongDual.toWeakDual (evaluate F (f (J (u t)))) := by
  let D : E →L⋆[ℂ] F := f.toLinearIsometry.toContinuousLinearMap.comp
    (J.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  have hD (T : E) (i : I) : (D T).val i = (T.val i).adjoint := by
    change (f (J (e.symm T))).val i = _
    rw [hJ, LinearIsometryEquiv.apply_symm_apply]
  have hd := continuous_evaluate_adjoint E F D hD (u := fun t => e (u t)) hu
  change Continuous (fun t => StrongDual.toWeakDual
    (evaluate F (f (J (e.symm (e (u t))))))) at hd
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd

end WStar.OperatorPredual
