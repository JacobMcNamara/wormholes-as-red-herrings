module

public import Wormholes.IntervalNormalReconstruction
public import Wormholes.AntiunitaryParityPhase

/-!
# Compatibility with boundary maps, the two squares, and the target phase
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

theorem barMap_post (u : normalOps.Iso B C) (f : source.Hom A B) :
    barMap (normalOps.post u f) = normalOps.post (normalBarIso u) (barMap f) := by
  change IntervalBordism A.pt B.pt at f
  change Signed B.pt C.pt at u
  have he : Signed.comp (dualPermutation A.normalSign C.normalSign) (Signed.pair (Signed.ident A.pt) u) =
      Signed.comp (Signed.pair (SignedPoints.flipDual (A := B) (B := C) u) (Signed.ident A.pt))
        (dualPermutation A.normalSign B.normalSign) := by
    apply Signed.ext
    · ext i
      cases i <;> rfl
    · funext i
      rcases i with i|i
      · change A.normalSign i * 1 = 1 * A.normalSign i
        simp
      · change -C.normalSign (u.pointEquiv i) * u.weight i =
          (SignedPoints.flipDual (A := B) (B := C) u).weight i * -B.normalSign i
        rw [neg_mul,mul_neg,normalFrame_natural]
  change ((f.transport (Signed.pair (Signed.ident A.pt) u)).transport (dualPermutation A.normalSign
    C.normalSign)).dag = _
  erw [← transport_comp,he,transport_comp,dag_transport]
  rfl

theorem normalLabels (u : normalOps.Iso A B) :
    ConjugationConvention.ConjugateOnCylinders u (normalBarIso u) := by
  intro t _
  erw [normalCyl_eq]
  change barMap (normalOps.post u (IntervalDiagram.ident A.pt)) = _
  erw [barMap_post,barMap_id]
  rfl

theorem normalSpinLabels (A : SignedPoints) :
    ConjugationConvention.ConjugateOnCylinders (normalOps.twist A) (normalOps.twist A.bar) := by
  have he : normalBarIso (normalOps.twist A) = normalOps.twist A.bar := by
    apply Signed.ext
    · rfl
    · funext i
      change A.normalSign i * A.normalSign i * -1 = -1
      rw [Int.units_mul_self,one_mul]
  rw [← he]
  exact normalLabels _

variable {partitionFunction : PartitionFunction source.reflection}
  (𝒵 : FunctorialQFT.{h} normalOps partitionFunction)

theorem normal_even (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    normalSystem.𝒯 𝒵 A ((𝒵.grade A).parity x) =
      (𝒵.grade A.bar).parity (normalSystem.𝒯 𝒵 A x) :=
  normalSystem.even 𝒵 (normalSpinLabels A) x

theorem phase_square_strict (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    normalSystem.phased 𝒵 A.bar (normalSystem.phased 𝒵 A x) =
      ((SignedPoints.bar_bar A).symm ▸ x : 𝒵.evolution.stateSpace A.bar.bar) := by
  erw [normalSystem.phased_square 𝒵 A (normalSpinLabels A.bar),normalEquality]
  exact ConjugationConvention.map_equality 𝒵 _ _

theorem reflect_labels (A : SignedPoints) :
    ConjugationConvention.ConjugateOnCylinders (boundaryOps := normalOps) (A := A.bar) (C := A)
      (𝓡 A) (𝓡 A.bar) := by
  intro t _
  erw [normalCyl_eq]
  exact barMap_reflection A

theorem reflected_square (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    normalSystem.𝓡𝒯 𝒵 (𝓡 A) (normalSystem.𝓡𝒯 𝒵 (𝓡 A) x) =
      x :=
  normalSystem.𝓡𝒯_square_of_id 𝒵 (𝓡 A) (𝓡 A.bar) (reflect_labels A)
    ((Signed.ident_comp _).trans (Signed.ident_comp _)) x

end Wormholes.PinPair.IntervalModel.NormalConjugation
