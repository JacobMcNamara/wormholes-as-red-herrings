module

public import Wormholes.PinPlusCovering
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Complex.Circle

/-!
# The common central sign in Pinᶜ(V)

Use Pinᶜ(V) = (Pin⁺(V) × U(1))/⟨(−1,−1)⟩. The central element
[−1,1] equals [1,−1]. It acts trivially on orthogonal frames and
on the complex determinant line, and is nontrivial on the Pinᶜ bundle.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]

theorem diagonal_square : (pinDeck V, (-1 : Circle)) * (pinDeck V, -1) = 1 :=
  Prod.ext pinDeck_square (by change (-1 : Circle) * -1 = 1; rw [neg_mul_neg, one_mul])

theorem diagonal_central (x : pinPlus V × Circle) :
    (pinDeck V, (-1 : Circle)) * x = x * (pinDeck V, -1) :=
  Prod.ext (pinDeck_central x.1) (mul_comm _ x.2)

/-- The common order two subgroup of the product. -/
def diagonal : Subgroup (pinPlus V × Circle) where
  carrier := {x | x = 1 ∨ x = (pinDeck V, -1)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (diagonal_square V)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (diagonal_square V))

theorem mem_diagonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    (x : pinPlus V × Circle) : x ∈ diagonal V ↔ x = 1 ∨ x = (pinDeck V, -1) :=
  Iff.rfl

instance diagonal_normal : (diagonal V).Normal where
  conj_mem := by
    intro x hx g
    rw [mem_diagonal] at hx ⊢
    rcases hx with rfl | rfl
    · left
      rw [mul_one, mul_inv_cancel]
    · right
      rw [← diagonal_central, mul_assoc, mul_inv_cancel, mul_one]

instance diagonal_closed [FiniteDimensional ℝ V] :
    IsClosed (diagonal V : Set (pinPlus V × Circle)) := by
  change IsClosed ({1, (pinDeck V, -1)} : Set (pinPlus V × Circle))
  exact (Set.finite_singleton _).insert _ |>.isClosed

/-- The group Pinᶜ(V), for the Clifford convention v² = ‖v‖². -/
abbrev pinC := (pinPlus V × Circle) ⧸ diagonal V

namespace PinC

def mk : pinPlus V × Circle →* pinC V := QuotientGroup.mk' (diagonal V)

def incl : pinPlus V →* pinC V := (mk V).comp (MonoidHom.inl _ _)

def phase : Circle →* pinC V := (mk V).comp (MonoidHom.inr _ _)

def deck : pinC V := incl V (pinDeck V)

variable {V}

theorem mk_surjective : Function.Surjective (mk V) :=
  QuotientGroup.mk'_surjective (diagonal V)

theorem mk_eq_iff (x y : pinPlus V × Circle) :
    mk V x = mk V y ↔ x = y ∨ x = y * (pinDeck V, -1) := by
  rw [eq_comm, mk, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, hz, h⟩
    rcases (mem_diagonal z).mp hz with rfl | rfl
    · left
      rw [mul_one] at h
      exact h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨1, (diagonal V).one_mem, (mul_one y).trans h.symm⟩
    · exact ⟨_, (mem_diagonal _).mpr (Or.inr rfl), h.symm⟩

theorem incl_apply (x : pinPlus V) : incl V x = mk V (x, 1) := rfl

theorem phase_apply (z : Circle) : phase V z = mk V (1, z) := rfl

theorem incl_injective : Function.Injective (incl V) := by
  intro x y h
  rw [incl_apply, incl_apply, mk_eq_iff] at h
  rcases h with h | h
  · exact congrArg Prod.fst h
  · have he : (1 : Circle) = 1 * -1 := congrArg Prod.snd h
    rw [one_mul] at he
    exact (Circle.neg_ne_self 1 he.symm).elim

theorem phase_injective : Function.Injective (phase V) := by
  intro x y h
  rw [phase_apply, phase_apply, mk_eq_iff] at h
  rcases h with h | h
  · exact congrArg Prod.snd h
  · have he : (1 : pinPlus V) = 1 * pinDeck V := congrArg Prod.fst h
    rw [one_mul] at he
    exact (pinDeck_ne_one he.symm).elim

theorem mk_factor (x : pinPlus V × Circle) : mk V x = incl V x.1 * phase V x.2 := by
  rw [incl_apply, phase_apply, ← map_mul]
  congr 1
  exact Prod.ext (mul_one x.1).symm (one_mul x.2).symm

theorem phase_central (z : Circle) (x : pinC V) : phase V z * x = x * phase V z := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [phase_apply, ← map_mul, ← map_mul]
  exact congrArg (mk V) (Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm z y.2))

theorem deck_phase : deck V = phase V (-1) := by
  rw [deck, incl_apply, phase_apply, mk_eq_iff]
  right
  exact Prod.ext (one_mul _).symm (by change (1 : Circle) = -1 * -1; rw [neg_mul_neg, one_mul])

theorem deck_ne_one : deck V ≠ 1 := fun h =>
  pinDeck_ne_one (incl_injective (h.trans (map_one (incl V)).symm))

theorem deck_central (x : pinC V) : deck V * x = x * deck V := by
  rw [deck_phase, phase_central]

theorem deck_square : deck V * deck V = 1 := by
  rw [deck, ← map_mul, pinDeck_square, map_one]

variable [FiniteDimensional ℝ V]

theorem continuous_mk : Continuous (mk V) := QuotientGroup.continuous_mk

theorem continuous_incl : Continuous (incl V) :=
  continuous_mk.comp (continuous_id.prodMk continuous_const)

theorem continuous_phase : Continuous (phase V) :=
  continuous_mk.comp (continuous_const.prodMk continuous_id)

end PinC

end Wormholes.PinPlus
