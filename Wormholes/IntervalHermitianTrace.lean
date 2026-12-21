module

public import Wormholes.IntervalRhoIdentities

/-!
# Appendix A trace pairing after translation to the normal frame
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

/-- The identity used to pass from the first to the second line
of the trace computation must retain the twist, since the
two Hermitian structures now compose to the identity. -/
theorem trace_rho (A : SignedPoints) :
    Signed.comp (normalOps.twist A) (Signed.inv (hermitian A)) =
      Signed.comp (normalOps.twist A) (hermitian A.bar.dual) := by
  apply Signed.ext
  · rfl
  · funext i
    change -1 * (-1 : ℤˣ)⁻¹ = -1 * -1
    simp

/-- Dualizing at the outermost cut cancels that twist with the
one in the translated dual identity. The surviving leg is ρ at Aᵛ. -/
theorem trace_cut (A : SignedPoints) :
    dualArrow (A := A.bar.dual) (B := A)
      (Signed.comp (normalOps.twist A) (hermitian A.bar.dual)) =
        hermitian A.dual := by
  apply Signed.ext
  · rfl
  · funext i
    change ((-1 * A.normalSign i) * A.normalSign i * (-1 * -1))⁻¹ = -1
    simp [Int.units_mul_self]

/-- On the inner-product side, the extra twist on the bra cancels
the one on the inverse dual. The same leg ρ at Aᵛ survives. -/
theorem bra_ket_cut (A : SignedPoints) :
    Signed.comp (normalOps.twist A.bar)
      (Signed.inv (dualArrow (A := A) (B := A.bar.dual) (hermitian A))) =
        hermitian A.dual := by
  rw [(dual_rho A).1]
  apply Signed.ext
  · rfl
  · funext i
    change -1 * (((-1 : ℤˣ)⁻¹ * -1)⁻¹) = -1
    simp

/-- Both cuts of the trace-pairing proof have the very same label. -/
theorem trace_cut_eq_bra_ket (A : SignedPoints) :
    dualArrow (A := A.bar.dual) (B := A)
        (Signed.comp (normalOps.twist A) (Signed.inv (hermitian A))) =
      Signed.comp (normalOps.twist A.bar)
        (Signed.inv (dualArrow (A := A) (B := A.bar.dual) (hermitian A))) := by
  rw [trace_rho, trace_cut, bra_ket_cut]

/-- The equality of closed amplitudes holds for arbitrary parallel
bordisms and every admissible partition function. -/
theorem trace_pairing (partitionFunction : PartitionFunction source.reflection) (f g : source.Hom A B) :
    partitionFunction.ζ (source.bordismTrace (source.comp (source.dag f) g)) =
      partitionFunction.ζ (source.closed (source.comp (source.dag (source.ketBordism A B f))
        (source.ketBordism A B g))) :=
  congrArg partitionFunction.ζ (source.ketBordism_pairing f g).symm

/-- The amplitude of the super-trace with one spin insertion is the
actual inner product in the reflection-positive completion. -/
theorem supertrace_inner (partitionFunction : PartitionFunction source.reflection) (f g : source.Hom A B) :
    partitionFunction.ζ (normalClosure.str (normalOps.post (normalOps.twist A)
      (source.comp (source.dag f) g))) =
      inner ℂ ((partitionFunction.kernel (source.disj B A.bar)).ket (source.ketBordism A B f))
        ((partitionFunction.kernel (source.disj B A.bar)).ket (source.ketBordism A B g)) := by
  refine (congrArg partitionFunction.ζ (normalClosure.trace_eq_supertrace_twist (source.comp (source.dag f)
    g)).symm).trans ?_
  exact (trace_pairing partitionFunction f g).trans ((partitionFunction.kernel (source.disj B A.bar)).inner_ket
    _ _).symm

theorem supertrace_norm_sq (partitionFunction : PartitionFunction source.reflection) (f : source.Hom A B) :
    partitionFunction.ζ (normalClosure.str (normalOps.post (normalOps.twist A)
      (source.comp (source.dag f) f))) =
      (‖(partitionFunction.kernel (source.disj B A.bar)).ket (source.ketBordism A B f)‖ : ℂ) ^ 2 := by
  rw [supertrace_inner, inner_self_eq_norm_sq_to_K]
  rfl

/-- Formula for the dagger applied to ρ, expressed on boundary labels. -/
theorem rho_unitary (A : SignedPoints) :
    Signed.comp (Signed.inv (hermitian A))
      (Signed.comp (dualArrow (A := A.bar) (B := A.bar.dual.bar) (normalBarIso (hermitian A)))
        (hermitian A.bar.dual)) = Signed.inv (hermitian A) := by
  rw [(dual_bar_rho A).1]
  apply Signed.ext
  · rfl
  · funext i
    change (-1 : ℤˣ)⁻¹ * ((-1)⁻¹ * -1) = (-1)⁻¹
    simp

end Wormholes.PinPair.IntervalModel.NormalConjugation
