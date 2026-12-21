module

public import Wormholes.PinTestIntervals
public import Wormholes.DimensionOneOfExchange
public import Wormholes.SpinReflectionLine
public import Wormholes.Grading
public import Wormholes.HilbertPair

/-!
# The operators required on points, cups, and a single reversal
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
namespace Test

variable (H : Point → Type*) [∀ X, NormedAddCommGroup (H X)] [∀ X, InnerProductSpace ℂ (H X)]
  (G K : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Local requirements only. The first and second Hilbert pairs correspond
to (A,bar A) and ((A,bar A),A). The reversal exchanges the two outer
legs with an additional twist on the middle leg. Its action on two
equal-parity factors includes the graded permutation sign. -/
structure Realization where
  map : ∀ {X Y : Point}, Iso X Y → H X ≃ₗᵢ[ℂ] H Y
  ident : ∀ X x, map (PinPoint.ident X) x = x
  comp : ∀ {X Y Z} (g : Iso Y Z) (f : Iso X Y) x,
    map (PinPoint.comp g f) x = map g (map f x)
  grade : ∀ X, Grading (H X)
  pairGrade : Grading G
  pair : HilbertPair (H positivePoint) (H (bar positivePoint)) G
  triple : HilbertPair G (H positivePoint) K
  graded : ∀ {i j : Bool} {x y}, (grade positivePoint).Homogeneous i x →
    (grade (bar positivePoint)).Homogeneous j y →
    pairGrade.Homogeneous (i ^^ j) (pair.pure x y)
  ket : ℤˣ → G
  even : ∀ s, pairGrade.Homogeneous false (ket s)
  overlap : ∀ s t, inner ℂ (ket s) (ket t) =
    partition.ζ (ends.overlap (cup s) (cup t))
  first : G ≃ₗᵢ[ℂ] G
  first_pure : ∀ a b, first (pair.pure a b) = pair.pure (map (twist positivePoint) a) b
  first_cup : ∀ s t, intervalTransport s * (twist positivePoint).label⁻¹ = intervalTransport t →
    first (ket s) = ket t
  reversal : K ≃ₗᵢ[ℂ] K
  reversal_pure : ∀ {i : Bool} {a b}, (grade positivePoint).Homogeneous i a →
    (grade (bar positivePoint)).Homogeneous i b → ∀ y,
      reversal (triple.pure (pair.pure a b) y) =
        triple.pure (pair.pure y ((grade (bar positivePoint)).parity (map (twist (bar positivePoint)) b))) a
  contraction : ∀ x y, inner ℂ (triple.pure (ket 1) x)
    (reversal (triple.pure (ket 1) y)) = inner ℂ x (map path y)

/-- We require 𝒯̂_{Ā} 𝒯̂_A = 1 only at one point. The naturality
equation only uses the reflected cylinder. -/
def Realization.HasAntiunitaryWithPrescribedSquare (intervalModel : Realization H G K) : Prop :=
  ∃ (T : H positivePoint ≃ₗᵢ⋆[ℂ] H (bar positivePoint)) (V : H (bar positivePoint) ≃ₗᵢ⋆[ℂ] H positivePoint),
    (∀ x, intervalModel.map (barIso (PinPoint.reflection positivePoint)) (T x) = V (intervalModel.map
      (PinPoint.reflection positivePoint) x)) ∧ ∀ x, V (T x) = x

end Test
end Wormholes.PinPair
