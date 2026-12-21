module

public import Wormholes.BURegularHS
public import Wormholes.BUCanonicalFunctor

/-!
# Gluing computes the trace in the completion

The trace of a positive cylinder is the original thermal amplitude.
No fiber functor and no eigenbasis are needed to identify the trace.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

variable (partitionFunction traceFolds)

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

/-- The Hilbert–Schmidt norm on the image of the regular representation. -/
theorem hsNormSq_embedding (x : bordisms.HSHom partitionFunction A B) :
    hsNormSq cylinders (embedding.{w}.map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds x)) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← intoIdempotentCompletion_comp]
  exact hsNormSq_regularMap.{w} cylinders traceFolds x

theorem hsNormSq_bordism (f : bordisms.Hom A B) :
    hsNormSq cylinders ((canonicalFunctor.{w} partitionFunction traceFolds).map f) =
      ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace (bordisms.comp (bordisms.dag f) f))).re := by
  refine (hsNormSq_embedding.{w} (cylinders := cylinders) partitionFunction traceFolds (bordisms.ket
    partitionFunction f)).trans ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), bordisms.overlap, tracePairing]
  rfl

/-- At positive times the semigroup law is a positive factorization. -/
theorem ofBordism_cylinder_square (A : Obj) {t : ℝ} (ht : 0 < t) :
    (canonicalFunctor.{w} partitionFunction traceFolds).map (cylinders.cyl A t) =
      (canonicalFunctor partitionFunction traceFolds).map (cylinders.cyl A (t/2)) ≫
        dagger ((canonicalFunctor partitionFunction traceFolds).map (cylinders.cyl A (t/2))) := by
  rw [show dagger ((canonicalFunctor.{w} partitionFunction traceFolds).map (cylinders.cyl A (t/2))) =
      (canonicalFunctor partitionFunction traceFolds).map (bordisms.dag (cylinders.cyl A (t/2))) from
      ((canonicalFunctor partitionFunction traceFolds).adjoint _).symm, ← BordismDaggerFunctor.comp,
        cylinders.self A _ (half_pos ht),
    ← cylinders.add A _ _ (half_pos ht) (half_pos ht), add_halves]

theorem positiveTrace_cylinder (A : Obj) {t : ℝ} (ht : 0 < t) :
    positiveTrace cylinders ((canonicalFunctor.{w} partitionFunction traceFolds).map (cylinders.cyl A t)) =
      ENNReal.ofReal (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A t))).re := by
  rw [ofBordism_cylinder_square partitionFunction traceFolds cylinders A ht, ← hsNormSq, hsNormSq_bordism,
    cylinders.self A _ (half_pos ht), ← cylinders.add A _ _ (half_pos ht) (half_pos ht), add_halves]

end Wormholes.TracePairingData.CBU
