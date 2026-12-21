module

public import Wormholes.PositiveRadical

/-!
# It suffices to test the commutator on individual basis states
-/

@[expose] public noncomputable section

namespace Wormholes.FormRadical

variable {α : Type*}
  (b : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ) →ₗ[ℝ] ℝ)
  (hs : ∀ x y, b x y = b y x) (hp : ∀ x, 0 ≤ b x x)
  (A B : Module.End ℝ (α →₀ ℝ))

def commuteError (a : α) : α →₀ ℝ :=
  A (B (Finsupp.single a 1)) - B (A (Finsupp.single a 1))

include hs hp in
theorem commute_iff :
    (∀ x y, b (A (B x)) y = b (B (A x)) y) ↔
      ∀ a, b (commuteError A B a) (commuteError A B a) = 0 := by
  constructor
  · intro h a
    apply (mem_ker_iff_diagonal b hs hp _).mp
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [commuteError, map_sub, LinearMap.sub_apply, h, sub_self]
    rfl
  · intro h x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
    | single a r =>
      have ha := LinearMap.mem_ker.mp ((mem_ker_iff_diagonal b hs hp _).mpr (h a))
      rw [commuteError, map_sub, sub_eq_zero] at ha
      have hr : Finsupp.single a r = r • Finsupp.single a 1 := by simp
      rw [hr]
      simp only [map_smul, ha]


end Wormholes.FormRadical
