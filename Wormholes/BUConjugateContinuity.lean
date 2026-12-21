module

public import Wormholes.AntiunitaryTransport
public import Wormholes.BUDaggerNormal

/-!
# Normality of conjugation on supported Hilbert sums

An antiunitary transport of both ends of every matrix entry gives a
contractive conjugate-linear map of arrows. After composing with the
dagger this map is linear and pulls each matrix coefficient back to a
matrix coefficient. The coefficient predual therefore gives weak-star
continuity on the entire hom space.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology
open Wormholes.OperatorPredual

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}
  (T : (X ⟶ Y) → (X' ⟶ Y')) (ρ : Obj → Obj)
  (e : ∀ A, X.ambient.overlapSpace (ρ A) ≃ₗᵢ⋆[ℂ] X'.ambient.overlapSpace A)
  (d : ∀ A, Y.ambient.overlapSpace (ρ A) ≃ₗᵢ⋆[ℂ] Y'.ambient.overlapSpace A)
  (hT : ∀ f A x, (T f).val.val A (e A x) = d A (f.val.val (ρ A) x))

include hT in
theorem conjugate_at (f : X ⟶ Y) (A : Obj) :
    (T f).val.val A = antiTransport (e A) (d A) (f.val.val (ρ A)) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (e A).surjective x
  rw [hT, antiTransport_map]

include hT in
theorem conjugate_norm_le (f : X ⟶ Y) : ‖T f‖ ≤ ‖f‖ := by
  apply norm_le (T f) (norm_nonneg _)
  intro A
  rw [conjugate_at T ρ e d hT, LinearIsometryEquiv.norm_map]
  exact norm_at_le f (ρ A)

/-- Conjugate linearity and boundedness follow from the coordinate formula. -/
def conjugateCLM : (X ⟶ Y) →L⋆[ℂ] (X' ⟶ Y') :=
  ({ toFun := T
     map_add' f g := by
       apply hom_ext
       apply BUSum.arrow_ext
       intro A x
       obtain ⟨y, rfl⟩ := (e A).surjective x
       change (T (f + g)).val.val A (e A y) =
         (T f).val.val A (e A y) + (T g).val.val A (e A y)
       rw [hT, hT, hT]
       exact map_add (d A) (f.val.val (ρ A) y) (g.val.val (ρ A) y)
     map_smul' c f := by
       apply hom_ext
       apply BUSum.arrow_ext
       intro A x
       obtain ⟨y, rfl⟩ := (e A).surjective x
       change (T (c • f)).val.val A (e A y) = star c • (T f).val.val A (e A y)
       rw [hT, hT]
       exact map_smulₛₗ (d A) c (f.val.val (ρ A) y) } :
       (X ⟶ Y) →ₗ⋆[ℂ] (X' ⟶ Y')).mkContinuous 1
    (fun f => (conjugate_norm_le T ρ e d hT f).trans_eq (one_mul _).symm)

variable {α : Type*}

include hT in
/-- Applying the dagger before conjugating converts the pullback of a
coefficient to a linear matrix coefficient with exchanged test vectors. -/
theorem normal_conjugate_after_dagger [TopologicalSpace α] {g : α → (Y ⟶ X)}
    (hg : Continuous fun a => weak (g a)) :
    Continuous fun a => weak (T (dagger (g a))) := by
  let L : (Y ⟶ X) →L[ℂ] (X' ⟶ Y') := (conjugateCLM T ρ e d hT).comp
    (daggerIsometry Y X).toLinearIsometry.toContinuousLinearMap
  refine continuous_evaluate_transport (operatorSpace Y X) (operatorSpace X' Y')
    (matrixEquiv Y X) (matrixEquiv X' Y') L ?_ (g := g) hg
  intro A x y
  obtain ⟨u, rfl⟩ := (e A).surjective x
  obtain ⟨v, rfl⟩ := (d A).surjective y
  refine ⟨ρ A, v, u, ?_⟩
  intro f
  change inner ℂ (d A v) ((T (dagger f)).val.val A (e A u)) =
    inner ℂ u (f.val.val (ρ A) v)
  rw [hT, antiunitary_inner_map]
  exact (f.val.val (ρ A)).adjoint_inner_left v u

include hT in
theorem normal_conjugate [TopologicalSpace α] {g : α → (X ⟶ Y)}
    (hg : Continuous fun a => weak (g a)) :
    Continuous fun a => weak (T (g a)) := by
  simpa only [dagger_dagger] using
    normal_conjugate_after_dagger T ρ e d hT (g := fun a => dagger (g a)) (normal_dagger hg)

include hT in
theorem continuous_weak_conjugate :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (T (fromWeak φ))) :=
  normal_conjugate T ρ e d hT (g := fun φ => fromWeak φ)
    (by simp only [weak_fromWeak]; exact continuous_id)

include hT in
/-- Conjugation preserves arbitrary weak-star limits. -/
theorem tendsto_weak_conjugate {ℓ : Filter α} {g : α → (X ⟶ Y)} {f : X ⟶ Y}
    (hg : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f))) :
    Tendsto (fun a => weak (T (g a))) ℓ (𝓝 (weak (T f))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_weak_conjugate T ρ e d hT).continuousAt.tendsto.comp hg

end Wormholes.TracePairingData.CBU
