module

public import Wormholes.IntervalKetBordism
public import Wormholes.IntervalDaggerTensor

/-!
# The endpoint permutations for duality and conjugation

The dual interchanges the input and output. For conjugation, `conjugateBordism`
uses the signed permutation with the specified endpoint signs and
then applies the dagger, restoring the order of input and output.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
/-- Duality interchanges the incoming and outgoing boundaries. The two
changes of frame at the ends of an interval differ by a sign. -/
def dualPermutation (u : α → ℤˣ) (v : β → ℤˣ) : Signed (α ⊕ β) (β ⊕ α) :=
  ⟨Equiv.sumComm α β, Sum.elim u (fun x => -v x)⟩

def conjugateBordism (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) : IntervalBordism α β :=
  (f.transport (dualPermutation u v)).dag

@[simp] theorem dag_conjugateBordism (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) :
    (conjugateBordism u v f).dag = f.transport (dualPermutation u v) := dag_dag _

theorem dualPermutation_ident (u : α → ℤˣ) :
    (ident α).transport (dualPermutation u u) = ident α := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x,rfl⟩ := (dualPermutation u u).pointEquiv.surjective y
    rw [transport_gluingData,IntervalGluingData.transport_mate]
    cases x <;> rfl
  · funext y
    obtain ⟨x,rfl⟩ := (dualPermutation u u).pointEquiv.surjective y
    rw [transport_gluingData,IntervalGluingData.transport_weight]
    cases x <;> simp [dualPermutation, ident, Int.units_mul_self]
  · rfl

@[simp] theorem conjugateBordism_ident (u : α → ℤˣ) :
    conjugateBordism u u (ident α) = ident α := by rw [conjugateBordism,dualPermutation_ident,dag_ident]

end IntervalDiagram

end Wormholes.PinPair
