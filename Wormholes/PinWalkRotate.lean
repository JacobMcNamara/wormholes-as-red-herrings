module

public import Wormholes.PinLoop

/-!
# Starting an alternating walk on its other matching

Shifting the initial edge preserves the cycle permutation and the individual
circle holonomies. Consequently it preserves the multiset of circles.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*}

open Equiv
open scoped Classical

namespace Pairing.Walk

variable {pairing₁ pairing₂ : Pairing α} (w : Walk pairing₁ pairing₂)

private theorem signed_step :
    SignedReindex pairing₁.order (w.leftReindex * paired w.step (fun _ => false)) := by
  obtain ⟨σ, r, hu⟩ := w.left
  refine ⟨σ * w.step, fun i => r (w.step i), ?_⟩
  rw [hu, mul_assoc]
  congr 1
  apply Equiv.ext
  rintro ⟨i, t⟩
  simp only [Perm.mul_apply, paired_apply, Bool.xor_false]

/-- Start each component with its `pairing₂` edge, then use the next `pairing₁` edge.
The orientation and the permutation of pair indices are unchanged. -/
def rotate : Walk pairing₂ pairing₁ where
  leftReindex := w.rightReindex
  rightReindex := w.leftReindex * paired w.step (fun _ => false)
  step := w.step
  left := w.right
  right := by exact signed_step w
  meet i := by
    simpa only [Perm.mul_apply, paired_apply, Bool.xor_false] using (w.next i).symm
  next i := by
    simpa only [Perm.mul_apply, paired_apply, Bool.xor_false] using (w.meet (w.step i)).symm

@[simp] theorem rotate_leftReindex : w.rotate.leftReindex = w.rightReindex := rfl

@[simp] theorem rotate_step : w.rotate.step = w.step := rfl

@[simp] theorem rotate_v_apply (i : α) (t : Bool) :
    w.rotate.rightReindex (i, t) = w.leftReindex (w.step i, t) := by
  simp only [rotate, Perm.mul_apply, paired_apply, Bool.xor_false]

variable [Fintype α] [DecidableEq α]

/-- A cyclic shift changes neither the transport around a component nor its
holonomy sign. -/
@[simp]
theorem rotate_hol (c : CycleIndex w.step) : w.rotate.hol c = w.hol c := by
  have hp : (∏ i ∈ cycleBlock w.step c, pairing₁.weight (w.leftReindex (w.step i, false))) =
      ∏ i ∈ cycleBlock w.step c, pairing₁.weight (w.leftReindex (i, false)) := by
    have h := Finset.prod_map (cycleBlock w.step c) w.step.toEmbedding
      (fun i => pairing₁.weight (w.leftReindex (i, false)))
    rw [cycleBlock_map] at h
    exact h.symm
  change (∏ i ∈ cycleBlock w.step c,
      pairing₂.weight (w.rightReindex (i, false)) * pairing₁.weight (w.rotate.rightReindex (i, false))) = _
  simp only [rotate_v_apply, hol, edge, Finset.prod_mul_distrib]
  rw [hp, mul_comm]

/-- Starting on the other matching preserves the multiset of circles,
before applying any scalar-valued invariant. -/
@[simp]
theorem rotate_loops : w.rotate.loops = w.loops := by
  have hh : w.rotate.hol = w.hol := funext w.rotate_hol
  change Multiplicative.ofAdd (Finset.univ.val.map w.rotate.hol) =
    Multiplicative.ofAdd (Finset.univ.val.map w.hol)
  exact congrArg (fun f : CycleIndex w.step → ℤˣ =>
    Multiplicative.ofAdd (Finset.univ.val.map f)) hh

end Pairing.Walk
end Wormholes.PinPair
