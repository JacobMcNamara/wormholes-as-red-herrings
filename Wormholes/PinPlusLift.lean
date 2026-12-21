module

public import Wormholes.PinPlusProduct

/-!
# The Pin⁺ group and its stabilized spin homomorphism

Use the unit-vector definition in the real Clifford algebra with v² = ‖v‖².
Reversion gives inversion here. Mathlib's general Clifford star negates
vectors, so the unitary condition with that star is used only on the
even target, where it agrees with reversion.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "i" => ι (form V)

/-- Finite products of real unit vectors in the Clifford algebra with v² = ‖v‖². -/
def pinPlus (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Submonoid (CliffordAlgebra (form V)) :=
  Submonoid.closure {x | ∃ v : V, ‖v‖ = 1 ∧ ι (form V) v = x}

theorem unit_mem_pinPlus {n : V} (hn : ‖n‖ = 1) : i n ∈ pinPlus V :=
  Submonoid.subset_closure ⟨n, hn, rfl⟩

theorem pinPlus_reverse {x : C[V]} (hx : x ∈ pinPlus V) :
    reverse x ∈ pinPlus V ∧ reverse x * x = 1 := by
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_left with
  | one => rw [reverse.map_one, one_mul]; exact ⟨(pinPlus V).one_mem, rfl⟩
  | mul_left x hx y _ ih =>
    rcases hx with ⟨v, hv, rfl⟩
    have hs : i v * i v = 1 := vector_sq (by simp [hv])
    rw [reverse.map_mul, reverse_ι, mul_assoc, ← mul_assoc (i v), hs, one_mul]
    exact ⟨(pinPlus V).mul_mem ih.1 (unit_mem_pinPlus hv), ih.2⟩

instance : Group (pinPlus V) where
  inv x := ⟨reverse x.val, (pinPlus_reverse x.property).1⟩
  inv_mul_cancel x := Subtype.ext (pinPlus_reverse x.property).2

def reflectionLift (n : V) (hn : ‖n‖ = 1) : pinPlus V := ⟨i n, unit_mem_pinPlus hn⟩

theorem reflectionLift_sq (n : V) (hn : ‖n‖ = 1) :
    reflectionLift n hn * reflectionLift n hn = 1 :=
  Subtype.ext (vector_sq (x := n) (by simp [hn]))

theorem stabilize_mem_spin (unitVector : L) (hd : ‖unitVector‖ = 1) {x : C[V]} (hx : x ∈ pinPlus V) :
    stabilize V unitVector hd x ∈ spinGroup (form StabilizedSpace) := by
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_left with
  | one => rw [map_one]; exact (spinGroup _).one_mem
  | mul_left x hx y _ ih =>
    rcases hx with ⟨n, hn, rfl⟩
    rw [map_mul, stabilize_ι]
    exact (spinGroup _).mul_mem (rho_mem_spin n unitVector hn hd) ih

/-- Send every lifted reflection to the two simultaneous π rotations. -/
def pinToSpin (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (unitVector : L) (hd : ‖unitVector‖ = 1) : pinPlus V →* spinGroup (form (Stabilized V L)) where
  toFun x := ⟨stabilize V unitVector hd x.val, stabilize_mem_spin unitVector hd x.property⟩
  map_one' := Subtype.ext (map_one (stabilize V unitVector hd))
  map_mul' x y := Subtype.ext (map_mul (stabilize V unitVector hd) x.val y.val)

theorem pinToSpin_val (unitVector : L) (hd : ‖unitVector‖ = 1) (x : pinPlus V) :
    (pinToSpin V unitVector hd x).val = stabilize V unitVector hd x.val := rfl

theorem pinToSpin_reflection (unitVector : L) (hd : ‖unitVector‖ = 1) (n : V) (hn : ‖n‖ = 1) :
    pinToSpin V unitVector hd (reflectionLift n hn) = (stabilizedFrame n unitVector hn hd).lift :=
  Subtype.ext (stabilize_ι unitVector hd n)

end Wormholes.PinPlus
