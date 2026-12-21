module

public import Wormholes.IntervalDagger
public import Wormholes.IntervalCylinderTensor

/-!
# Dagger, cylinders, and tensor products

Reflection followed by exchange preserves the identity cylinder and
commutes with tensoring links. The remaining identity law follows by dagger.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β γ δ : Type*}

@[simp] theorem dag_ident (α : Type*) : (ident α).dag = ident α := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    cases x <;> rfl
  · funext x
    cases x <;> simp [dag, reflect, transport, IntervalGluingData.reflect, IntervalGluingData.transport,
      Signed.swap, Signed.withPositiveSigns, ident]
  · rfl

@[simp] theorem comp_ident [Finite α] (f : IntervalBordism α β) : comp f (ident α) = f := by
  apply_fun dag using fun _ _ h => by simpa using congrArg dag h
  rw [dag_comp, dag_ident, ident_comp]

theorem dag_pair (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
    (pair f g).dag = pair f.dag g.dag := by
  simp only [pair, dag, reflect_transport, reflect_sum, ← transport_pair,
    ← transport_comp]
  apply congrArg (fun u => (f.reflect.sum g.reflect).transport u)
  apply Signed.ext
  · apply Equiv.ext
    rintro ((x | x) | (x | x)) <;> rfl
  · funext x
    rcases x with (x | x) | (x | x) <;>
      simp [Signed.comp, Signed.pair, Signed.withPositiveSigns, Signed.swap]

@[simp] theorem closed_dag (f : IntervalBordism Empty Empty) : closed f.dag = star (closed f) := rfl

end Wormholes.PinPair.IntervalDiagram
