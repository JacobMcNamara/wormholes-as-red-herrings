module

public import Wormholes.PinTestObstruction

/-!
# A solution of the local equations without imposing 𝒯̂_{Ā} 𝒯̂_A = 1
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
namespace Test

open scoped ComplexConjugate

def mulPair : HilbertPair ℂ ℂ ℂ where
  pure := ContinuousLinearMap.mul ℂ ℂ
  pure_inner := by
    intro a b c d
    change (b*d) * conj (a*c) = b * conj a * (d * conj c)
    rw [map_mul]
    ring
  pure_dense := by
    apply Submodule.eq_top_iff'.mpr
    intro z
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨1,z,one_mul z⟩

def scalar {X Y : Point} (f : Iso X Y) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := f.label * z
  invFun z := conj f.label * z
  left_inv z := by dsimp only; rw [← mul_assoc, mul_comm _ f.label, f.mul_conj, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, f.mul_conj, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' := by intro a b; change f.label * (a * b) = a * (f.label * b); ring
  norm_map' z := by change ‖f.label * z‖ = ‖z‖; rw [norm_mul, f.norm, one_mul]

def negativeGrade : Grading ℂ :=
  ⟨LinearIsometryEquiv.neg ℂ, fun x => neg_neg x⟩

def positiveGrade : Grading ℂ :=
  ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ => rfl⟩

theorem negativeGrade_even {x : ℂ} (h : negativeGrade.Homogeneous false x) : x = 0 :=
  neg_eq_self.mp h

/-- One odd complex line on every point, with the product of two lines
even. The graded sign in the reversal cancels its middle twist. -/
def oddLine : Realization (fun _ => ℂ) ℂ ℂ where
  map := scalar
  ident X x := one_mul x
  comp g f x := mul_assoc g.label f.label x
  grade _ := negativeGrade
  pairGrade := positiveGrade
  pair := mulPair
  triple := mulPair
  graded := by
    intro i j x y hx hy
    cases i <;> cases j
    · rfl
    · rw [negativeGrade_even hx, map_zero, zero_apply]
      exact positiveGrade.homogeneous_zero _
    · rw [negativeGrade_even hy, map_zero]
      exact positiveGrade.homogeneous_zero _
    · rfl
  ket s := (s : ℤ)
  even _ := rfl
  overlap := by
    intro s t
    rw [gram]
    change (t : ℤ) * conj ((s : ℤ) : ℂ) = _
    simp [mul_comm]
  first := LinearIsometryEquiv.neg ℂ
  first_pure := by
    intro a b
    change -(a*b) = (twist positivePoint).label * a * b
    rw [twist_label, neg_one_mul, neg_mul]
  first_cup := by
    intro s t h
    have hw (u : ℤˣ) : intervalTransport u = Complex.I * (u : ℤ) := by
      simp [intervalTransport, liftSign, axis, positivePoint, bar]
    rw [twist_first, hw, hw] at h
    have he := mul_left_cancel₀ Complex.I_ne_zero h
    change -((s : ℤ) : ℂ) = ((t : ℤ) : ℂ)
    simpa using he
  reversal := LinearIsometryEquiv.refl ℂ ℂ
  reversal_pure := by
    intro i a b _ _ y
    change a * b * y = y * (-((twist (bar positivePoint)).label * b)) * a
    rw [twist_label]
    ring
  contraction := by
    intro x y
    change inner ℂ (((((1 : ℤˣ) : ℤ) : ℂ)) * x) (((((1 : ℤˣ) : ℤ) : ℂ)) * y) =
      inner ℂ x (path.label * y)
    rw [path_identity, ident_label, Units.val_one, Int.cast_one, one_mul, one_mul]

theorem local_test :
    Nonempty (Realization (fun _ => ℂ) ℂ ℂ) ∧
      ¬ ∃ 𝒵 : Realization (fun _ => ℂ) ℂ ℂ, 𝒵.HasAntiunitaryWithPrescribedSquare :=
  ⟨⟨oddLine⟩, fun ⟨𝒵,hN⟩ => 𝒵.no_naturalAntiunitary hN⟩

end Test
end Wormholes.PinPair
