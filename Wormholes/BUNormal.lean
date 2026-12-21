module

public import Wormholes.BUPredual
public import Wormholes.OperatorTransport

/-!
# Separate normality of composition

Arrows are evaluated on their Banach preduals to express weak-star
continuity. Composing on the left changes the input of a matrix coefficient.
Composing on the right acts by the adjoint on its testing vector.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace
open Wormholes.OperatorPredual

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

def precompCLM (f : X ⟶ Y) : (Y ⟶ V) →L[ℂ] (X ⟶ V) :=
  (Linear.leftComp ℂ V f).mkContinuous ‖f‖
    (fun g => (comp_norm_le f g).trans_eq (mul_comm _ _))

def postcompCLM (g : Y ⟶ V) : (X ⟶ Y) →L[ℂ] (X ⟶ V) :=
  (Linear.rightComp ℂ X g).mkContinuous ‖g‖ (fun f => comp_norm_le f g)

/-- Regard an arrow in the dual of its predual with the weak-star topology. -/
def weak (f : X ⟶ Y) : WeakDual ℂ (Predual X Y) :=
  StrongDual.toWeakDual (homDual X Y f)

def fromWeak (φ : WeakDual ℂ (Predual X Y)) : X ⟶ Y :=
  (homDual X Y).symm (WeakDual.toStrongDual φ)

@[simp] theorem weak_fromWeak (φ : WeakDual ℂ (Predual X Y)) : weak (fromWeak φ) = φ := by
  unfold weak fromWeak
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

@[simp] theorem fromWeak_weak (f : X ⟶ Y) : fromWeak (weak f) = f :=
  (homDual X Y).symm_apply_apply f

variable {T : Type*} [TopologicalSpace T]

/-- Composition with a fixed first arrow preserves weak-star continuous families. -/
theorem normal_precomp (f : X ⟶ Y) {g : T → (Y ⟶ V)}
    (hg : Continuous fun t => weak (g t)) :
    Continuous fun t => weak (f ≫ g t) := by
  refine continuous_evaluate_transport (operatorSpace Y V) (operatorSpace X V)
    (matrixEquiv Y V) (matrixEquiv X V) (precompCLM f) ?_ (g := g) hg
  intro A x y
  exact ⟨A, f.val.val A x, y, fun _ => rfl⟩

/-- Composition with a fixed second arrow preserves weak-star continuous families. -/
theorem normal_postcomp (g : Y ⟶ V) {f : T → (X ⟶ Y)}
    (hf : Continuous fun t => weak (f t)) :
    Continuous fun t => weak (f t ≫ g) := by
  refine continuous_evaluate_transport (operatorSpace X Y) (operatorSpace X V)
    (matrixEquiv X Y) (matrixEquiv X V) (postcompCLM g) ?_ (g := f) hf
  intro A x y
  exact ⟨A, x, (g.val.val A).adjoint y,
    fun k => ((g.val.val A).adjoint_inner_left (k.val.val A x) y).symm⟩

theorem continuous_weak_precomp (f : X ⟶ Y) :
    Continuous (fun φ : WeakDual ℂ (Predual Y V) => weak (f ≫ fromWeak φ)) :=
  normal_precomp f (g := fun φ => fromWeak φ) (by simp only [weak_fromWeak]; exact continuous_id)

theorem continuous_weak_postcomp (g : Y ⟶ V) :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (fromWeak φ ≫ g)) :=
  normal_postcomp g (f := fun φ => fromWeak φ) (by simp only [weak_fromWeak]; exact continuous_id)

end Wormholes.TracePairingData.CBU
