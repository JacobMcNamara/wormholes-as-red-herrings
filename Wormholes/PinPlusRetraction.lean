module

public import Wormholes.PinPlusFaithful

/-!
# A linear retraction of stabilization on the entire Clifford algebra

Write t for the ordered product of the three auxiliary unit vectors.
An even word includes unchanged and an odd word includes with a final t.
Changing all three auxiliary signs separates these pieces. Multiplication
by -t on the right removes the final t, since t squares to -1.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  (unitVector : L) (hd : ‖unitVector‖ = 1)

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "D" => WithLp 2 (L × WithLp 2 (L × L))
local notation "i" => ι (form V)
local notation "j" => ι (form (Stabilized V L))
local notation "c" => includeLeft V D
local notation "σ" => stabilizedClifford (LinearIsometryEquiv.refl ℝ V) (LinearIsometryEquiv.neg ℝ (E := L))
local notation "φ" => stabilize V unitVector hd

/-- The volume element of the ordered triple of auxiliary axes. -/
def auxiliaryVolume (u : {v : L // ‖v‖ = 1}) : C[StabilizedSpace] :=
  j (right (left u.val)) * cliffordProduct (right (right (left u.val))) (right (right (right u.val)))

local notation "t" => auxiliaryVolume V (Subtype.mk unitVector hd)

private theorem commute_cliffordProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z : E} (h : inner ℝ z x = 0) (k : inner ℝ z y = 0) :
    cliffordProduct x y * ι (form E) z = ι (form E) z * cliffordProduct x y := by
  rw [cliffordProduct, mul_assoc, vector_swap k, mul_neg, ← mul_assoc, vector_swap h, neg_mul, neg_neg,
    mul_assoc]

theorem auxiliaryVolume_sq : t * t = -1 := by
  let a : StabilizedSpace := right (left unitVector)
  let b : StabilizedSpace := right (right (left unitVector))
  let e : StabilizedSpace := right (right (right unitVector))
  have ha : inner ℝ a a = 1 := by simp [a, left, right, hd]
  have hb : inner ℝ b b = 1 := by simp [b, left, right, hd]
  have he : inner ℝ e e = 1 := by simp [e, right, hd]
  have h : cliffordProduct b e * j a = j a * cliffordProduct b e :=
    commute_cliffordProduct (by simp [a, b, left, right]) (by simp [a, e, left, right])
  change j a * cliffordProduct b e * (j a * cliffordProduct b e) = -1
  rw [mul_assoc, ← mul_assoc (cliffordProduct b e), h, mul_assoc (j a), cliffordProduct_sq hb he
    (by simp [b, e, left, right]), mul_neg_one, mul_neg, vector_sq ha]

private theorem rho_factor (v : V) : rho v unitVector = c (i v) * t := by
  rw [rho, cliffordProduct, includeLeft_ι, auxiliaryVolume, mul_assoc]

theorem auxiliaryVolume_mul_rho (v : V) : t * rho v unitVector = c (i v) := by
  have h : t * j (left v) = -(j (left v) * t) := by
    let a : StabilizedSpace := right (left unitVector)
    let b : StabilizedSpace := right (right (left unitVector))
    let e : StabilizedSpace := right (right (right unitVector))
    have h₁ : cliffordProduct b e * j (left v) = j (left v) * cliffordProduct b e :=
      commute_cliffordProduct (by simp [b, left, right]) (by simp [e, left, right])
    have h₂ : inner ℝ (left v : StabilizedSpace) a = 0 := by simp [a, left, right]
    change j a * cliffordProduct b e * j (left v) = -(j (left v) * (j a * cliffordProduct b e))
    rw [mul_assoc, h₁, ← mul_assoc, vector_swap h₂, neg_mul, mul_assoc]
  rw [rho_factor V unitVector hd, includeLeft_ι, ← mul_assoc, h, neg_mul, mul_assoc,
    auxiliaryVolume_sq, mul_neg_one, neg_neg]

private theorem split (x : C[V]) :
    ∃ e o : C[V], x = e + o ∧ φ x = c e + c o * t ∧ σ (φ x) = c e - c o * t := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r =>
    refine ⟨algebraMap ℝ _ r, 0, ?_⟩
    simp only [AlgHom.commutes, AlgEquiv.commutes, map_zero, zero_mul, add_zero, sub_zero,
      and_self]
  | add x y hx hy =>
    obtain ⟨e, o, he, ho, hs⟩ := hx
    obtain ⟨f, p, hf, hp, hr⟩ := hy
    refine ⟨e + f, o + p, ?_, ?_, ?_⟩
    · rw [he, hf, add_add_add_comm]
    · rw [map_add, ho, hp, map_add, map_add, add_mul, add_add_add_comm]
    · rw [map_add, map_add, hs, hr, map_add, map_add, add_mul]
      abel
  | mul_ι v x hx =>
    obtain ⟨e, o, he, ho, hs⟩ := hx
    have hf : σ (rho v unitVector) = -rho v unitVector := by
      rw [rho_natural]
      exact rho_neg_det v unitVector
    have h₁ : c e * rho v unitVector = c (e * i v) * t := by
      rw [rho_factor V unitVector hd, map_mul, mul_assoc]
    have h₂ : c o * t * rho v unitVector = c (o * i v) := by
      rw [mul_assoc, auxiliaryVolume_mul_rho, map_mul]
    refine ⟨o * i v, e * i v, ?_, ?_, ?_⟩
    · rw [he, add_mul, add_comm]
    · rw [map_mul, stabilize_ι, ho, add_mul, h₁, h₂, add_comm]
    · rw [map_mul, map_mul, hs, stabilize_ι, hf, mul_neg, sub_mul, h₁, h₂, neg_sub]

/-- Strip the auxiliary volume from the odd piece and project both pieces
back onto the original Clifford algebra. -/
def unstabilize : C[StabilizedSpace] →ₗ[ℝ] C[V] where
  toFun y := (2 : ℝ)⁻¹ • retractLeft V D (y + σ y - (y - σ y) * t)
  map_add' x y := by
    rw [map_add, add_add_add_comm x y, add_sub_add_comm x y, add_mul, add_sub_add_comm,
      map_add, smul_add]
  map_smul' r y := by
    rw [map_smul, ← smul_add, ← smul_sub, smul_mul_assoc, ← smul_sub, map_smul,
      RingHom.id_apply, smul_comm]

theorem unstabilize_stabilize (x : C[V]) : unstabilize V unitVector hd (φ x) = x := by
  obtain ⟨e, o, he, ho, hs⟩ := split V unitVector hd x
  have h : φ x + σ (φ x) = c e + c e := by rw [hs, ho]; abel
  have k : φ x - σ (φ x) = c o * t + c o * t := by rw [hs, ho]; abel
  change (2 : ℝ)⁻¹ • retractLeft V D (φ x + σ (φ x) - (φ x - σ (φ x)) * t) = x
  rw [h, k, add_mul, mul_assoc, auxiliaryVolume_sq, mul_neg_one, ← neg_add,
    sub_neg_eq_add, add_add_add_comm, ← map_add c, ← he, ← two_smul ℝ,
    map_smul, retractLeft_includeLeft, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem stabilize_injective : Function.Injective (stabilize V unitVector hd) :=
  Function.LeftInverse.injective (unstabilize_stabilize V unitVector hd)

end Wormholes.PinPlus
