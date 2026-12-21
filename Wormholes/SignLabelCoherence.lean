module

public import Wormholes.SignLabels

/-!
# Coherence for signed point labels

The covariant operation `flipDual` is the inverse dual. Thus the
contravariant dual in Appendix A is its composite with `Signed.inv`.
All equalities here are of signed bijections, before taking determinants.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.SignedPoints

section
variable {α β γ : Type} (a : α → ℤˣ) (b : β → ℤˣ) (c : γ → ℤˣ)
  (x : α → ℤˣ) (y : β → ℤˣ)

/-- Multiply by the two endpoint signs. -/
private def flags (f : Signed α β) : Signed α β :=
  ⟨f.pointEquiv, fun i => a i * b (f.pointEquiv i) * f.weight i⟩

private theorem flags_ident : flags a a (Signed.ident α) = Signed.ident α := by
  apply Signed.ext
  · rfl
  · funext i
    simp [flags, Int.units_mul_self]

private theorem flags_comp (g : Signed β γ) (f : Signed α β) :
    flags a c (Signed.comp g f) = Signed.comp (flags b c g) (flags a b f) := by
  apply Signed.ext
  · rfl
  · funext i
    simp only [flags, Signed.comp_pointEquiv_apply, Signed.comp_weight]
    calc
      _ = (b (f.pointEquiv i) * b (f.pointEquiv i)) * (a i * c (g.pointEquiv (f.pointEquiv i)) * (g.weight
        (f.pointEquiv i) * f.weight i)) := by
        rw [Int.units_mul_self, one_mul]
      _ = _ := by ac_rfl

private theorem flags_inv (f : Signed α β) :
    flags b a (Signed.inv f) = Signed.inv (flags a b f) := by
  apply Signed.ext
  · rfl
  · funext i
    simp only [flags, Signed.inv_pointEquiv_apply, Signed.inv_weight, Int.units_inv_eq_self,
      Equiv.apply_symm_apply]
    rw [mul_comm (b i)]

private theorem flags_twice (f : Signed α β) : flags a b (flags a b f) = f := by
  apply Signed.ext
  · rfl
  · funext i
    exact cancel_twice _ _

private theorem flags_neg (f : Signed α β) :
    flags (fun i => -1 * a i) (fun i => -1 * b i) f = flags a b f := by
  apply Signed.ext
  · rfl
  · funext i
    simp [flags]

private theorem flags_comm (f : Signed α β) :
    flags x y (flags a b f) = flags a b (flags x y f) := by
  apply Signed.ext
  · rfl
  · funext i
    simp only [flags]
    ac_rfl

private theorem flags_twist : flags a a (Signed.twist α) = Signed.twist α := by
  apply Signed.ext
  · rfl
  · funext i
    simp [flags, Int.units_mul_self]

end

variable (A B C E : SignedPoints)

theorem flipDual_ident :
    flipDual (A := A) (B := A) (Signed.ident A.pt) = Signed.ident A.pt :=
  flags_ident A.normalSign

theorem flipBar_ident :
    flipBar (A := A) (B := A) (Signed.ident A.pt) = Signed.ident A.pt :=
  flipBar_of_flags A A _ (fun _ => rfl) (fun _ => rfl)

theorem flipDual_comp (g : Signed B.pt C.pt) (f : Signed A.pt B.pt) :
    flipDual (A := A) (B := C) (Signed.comp g f) =
      Signed.comp (flipDual (A := B) (B := C) g) (flipDual (A := A) (B := B) f) :=
  flags_comp A.normalSign B.normalSign C.normalSign g f

theorem flipBar_comp (g : Signed B.pt C.pt) (f : Signed A.pt B.pt) :
    flipBar (A := A) (B := C) (Signed.comp g f) =
      Signed.comp (flipBar (A := B) (B := C) g) (flipBar (A := A) (B := B) f) := by
  change flags A.gaugeSign C.gaugeSign (flags A.normalSign C.normalSign (Signed.comp g f)) = _
  rw [flags_comp A.normalSign B.normalSign C.normalSign, flags_comp A.gaugeSign B.gaugeSign C.gaugeSign]
  rfl

theorem flipDual_pair (f : Signed A.pt B.pt) (g : Signed C.pt E.pt) :
    flipDual (A := A.sum C) (B := B.sum E) (Signed.pair f g) =
      Signed.pair (flipDual (A := A) (B := B) f) (flipDual (A := C) (B := E) g) := by
  apply Signed.ext
  · rfl
  · funext i
    cases i <;> rfl

theorem flipBar_pair (f : Signed A.pt B.pt) (g : Signed C.pt E.pt) :
    flipBar (A := A.sum C) (B := B.sum E) (Signed.pair f g) =
      Signed.pair (flipBar (A := A) (B := B) f) (flipBar (A := C) (B := E) g) := by
  apply Signed.ext
  · rfl
  · funext i
    cases i <;> rfl

theorem rho_sum : rho (A.sum B) = Signed.pair (rho A) (rho B) := by
  apply Signed.ext
  · ext i
    cases i <;> rfl
  · rfl

theorem flipDual_inv (f : Signed A.pt B.pt) :
    flipDual (A := B) (B := A) (Signed.inv f) =
      Signed.inv (flipDual (A := A) (B := B) f) := flags_inv A.normalSign B.normalSign f

theorem flipBar_inv (f : Signed A.pt B.pt) :
    flipBar (A := B) (B := A) (Signed.inv f) =
      Signed.inv (flipBar (A := A) (B := B) f) := by
  change flags B.gaugeSign A.gaugeSign (flags B.normalSign A.normalSign (Signed.inv f)) = _
  rw [flags_inv, flags_inv]
  rfl

theorem flipDual_twice (f : Signed A.pt B.pt) :
    flipDual (A := A.dual) (B := B.dual) (flipDual (A := A) (B := B) f) = f :=
  (flags_neg A.normalSign B.normalSign (flags A.normalSign B.normalSign f)).trans (flags_twice A.normalSign
    B.normalSign f)

theorem flipBar_twice (f : Signed A.pt B.pt) :
    flipBar (A := A.bar) (B := B.bar) (flipBar (A := A) (B := B) f) = f := by
  change flags (fun i => -1 * A.gaugeSign i) (fun i => -1 * B.gaugeSign i)
    (flags A.normalSign B.normalSign (flags A.gaugeSign B.gaugeSign (flags A.normalSign B.normalSign f))) = f
  rw [flags_neg, ← flags_comm A.normalSign B.normalSign A.gaugeSign B.gaugeSign (flags A.normalSign
    B.normalSign f), flags_twice, flags_twice]

theorem flipDual_flipBar (f : Signed A.pt B.pt) :
    flipDual (A := A.bar) (B := B.bar) (flipBar (A := A) (B := B) f) =
      flipBar (A := A.dual) (B := B.dual) (flipDual (A := A) (B := B) f) := by
  change flags A.normalSign B.normalSign (flags A.gaugeSign B.gaugeSign (flags A.normalSign B.normalSign f)) =
    flags A.gaugeSign B.gaugeSign (flags (fun i => -1 * A.normalSign i) (fun i => -1 * B.normalSign i)
      (flags A.normalSign B.normalSign f))
  rw [flags_neg, ← flags_comm A.normalSign B.normalSign A.gaugeSign B.gaugeSign (flags A.normalSign
    B.normalSign f)]

theorem flipDual_twist :
    flipDual (A := A) (B := A) (Signed.twist A.pt) = Signed.twist A.pt :=
  flags_twist A.normalSign

theorem flipBar_twist :
    flipBar (A := A) (B := A) (Signed.twist A.pt) = Signed.twist A.pt :=
  flipBar_of_flags A A _ (fun _ => rfl) (fun _ => rfl)

/-- The conjugate inverse dual acts by just the two gauges. -/
theorem flipDual_flipBar_weight (f : Signed A.pt B.pt) (i : A.pt) :
    (flipDual (A := A.bar) (B := B.bar) (flipBar (A := A) (B := B) f)).weight i =
      A.gaugeSign i * B.gaugeSign (f.pointEquiv i) * f.weight i := by
  have h : flags A.normalSign B.normalSign (flags A.gaugeSign B.gaugeSign (flags A.normalSign B.normalSign
    f)) = flags A.gaugeSign B.gaugeSign f := by
    rw [flags_comm A.normalSign B.normalSign A.gaugeSign B.gaugeSign, flags_twice]
  exact congrArg (fun u => u.weight i) h

/-- Unitarity in the Hermitian structures, on all signed boundary maps. -/
theorem rho_natural (f : Signed A.pt B.pt) :
    Signed.comp (flipDual (A := A.bar) (B := B.bar) (flipBar (A := A) (B := B) f)) (rho A) =
      Signed.comp (rho B) f := by
  apply Signed.ext
  · rfl
  · funext i
    change (flipDual (A := A.bar) (B := B.bar) (flipBar (A := A) (B := B) f)).weight i *
      A.gaugeSign i = B.gaugeSign (f.pointEquiv i) * f.weight i
    rw [flipDual_flipBar_weight]
    calc
      _ = (A.gaugeSign i * A.gaugeSign i) * (B.gaugeSign (f.pointEquiv i) * f.weight i) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]

/-! The three chains of Appendix A. -/

theorem flipBar_rho :
    flipBar (A := A) (B := A.bar.dual) (rho A) =
      Signed.comp (rho A.bar) (Signed.inv (Signed.twist A.bar.pt)) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.gaugeSign i * (-1 * A.gaugeSign i) * (A.normalSign i * (-1 * A.normalSign i) * A.gaugeSign i) =
      -1 * A.gaugeSign i * (-1 : ℤˣ)⁻¹
    simp [Int.units_mul_self]

theorem flipBar_rho_inv :
    flipBar (A := A) (B := A.bar.dual) (rho A) = Signed.inv (rho A.dual) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.gaugeSign i * (-1 * A.gaugeSign i) * (A.normalSign i * (-1 * A.normalSign i) * A.gaugeSign i) =
      (A.gaugeSign i)⁻¹
    simp [Int.units_mul_self, Int.units_inv_eq_self]

theorem flipDual_rho :
    flipDual (A := A) (B := A.bar.dual) (rho A) = Signed.inv (rho A.bar) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * (-1 * A.normalSign i) * A.gaugeSign i = (-1 * A.gaugeSign i)⁻¹
    rw [Int.units_inv_eq_self]
    simp [Int.units_mul_self]

theorem vee_rho :
    Signed.inv (flipDual (A := A) (B := A.bar.dual) (rho A)) = rho A.bar := by
  apply Signed.ext
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * A.gaugeSign i)⁻¹ = -1 * A.gaugeSign i
    rw [Int.units_inv_eq_self]
    simp [Int.units_mul_self]

theorem vee_rho_twist :
    Signed.inv (flipDual (A := A) (B := A.bar.dual) (rho A)) =
      Signed.comp (Signed.inv (rho A.dual)) (Signed.twist A.bar.pt) := by
  apply Signed.ext
  · rfl
  · funext i
    change (A.normalSign i * (-1 * A.normalSign i) * A.gaugeSign i)⁻¹ = (A.gaugeSign i)⁻¹ * -1
    rw [Int.units_inv_eq_self, Int.units_inv_eq_self]
    simp [Int.units_mul_self]

theorem vee_bar_rho :
    Signed.inv (flipDual (A := A.bar) (B := A.bar.dual.bar)
      (flipBar (A := A) (B := A.bar.dual) (rho A))) = Signed.inv (rho A.bar.dual) := by
  apply Signed.ext
  · rfl
  · funext i
    change ((flipDual (A := A.bar) (B := A.bar.dual.bar)
      (flipBar (A := A) (B := A.bar.dual) (rho A))).weight i)⁻¹ = (-1 * A.gaugeSign i)⁻¹
    erw [flipDual_flipBar_weight A A.bar.dual (rho A)]
    change (A.gaugeSign i * (-1 * A.gaugeSign i) * A.gaugeSign i)⁻¹ = _
    rw [mul_left_comm, Int.units_mul_self, mul_one]

theorem vee_bar_rho_twist :
    Signed.inv (flipDual (A := A.bar) (B := A.bar.dual.bar)
      (flipBar (A := A) (B := A.bar.dual) (rho A))) =
        Signed.comp (rho A) (Signed.twist A.pt) := by
  refine (vee_bar_rho A).trans ?_
  apply Signed.ext
  · rfl
  · funext i
    change (-1 * A.gaugeSign i)⁻¹ = A.gaugeSign i * -1
    rw [Int.units_inv_eq_self, mul_comm]

end Wormholes.SignModel.SignedPoints
