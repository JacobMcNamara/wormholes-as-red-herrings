module

public import Wormholes.IntervalBoundaryMaps
public import Wormholes.SignLabels
public import Wormholes.IntervalPoint
public import Wormholes.BordismHermitianStructure

/-!
# Duality on signed interval bordisms

For N : A → B the dual N^∨ runs from B^∨ to A^∨. Its endpoint permutation
interchanges the two sets of points. The weights are d at the old input
and −d at the old output, where d is the normal sign. For an isomorphism,
`inverseDualIso` denotes the inverse dual, which acts covariantly.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData Bordisms

def eta (A : SignedPoints) : ops.Iso A A.dual.dual := Signed.ident A.pt
def rho (A : SignedPoints) : ops.Iso A A.bar.dual := A.rho
def inverseDualIso {A B : SignedPoints} (u : ops.Iso A B) : ops.Iso A.dual B.dual :=
  SignedPoints.flipDual (A := A) (B := B) u

def dualHom {A B : SignedPoints} (f : sys.Hom A B) : sys.Hom B.dual A.dual :=
  f.transport (dualPermutation A.normalSign B.normalSign)

def dualizeInput (A B : SignedPoints) : sys.Hom A B ≃ sys.Hom SignedPoints.empty (B.sum A.dual) :=
  IntervalDiagram.ketBordism A.normalSign B.pt

theorem dualizeInput_post_map {A B C : SignedPoints} (v : ops.Iso B C) (f : sys.Hom A B) :
    dualizeInput A C (f.transport (Signed.pair (Signed.ident A.pt) v)) =
      (dualizeInput A B f).transport
        (Signed.pair (Signed.ident Empty) (Signed.pair v (Signed.ident A.pt))) := by
  change IntervalBordism A.pt B.pt at f
  change Signed B.pt C.pt at v
  change (f.transport _).transport _ = (f.transport _).transport _
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys] at *
  rw [← transport_comp, ← transport_comp]
  apply congrArg f.transport
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    cases x <;> simp [Signed.comp, Signed.pair, ketPermutation]

theorem dualizeInput_pre_map {A B C : SignedPoints} (v : ops.Iso A B) (f : sys.Hom A C) :
    dualizeInput B C (f.transport (Signed.pair v (Signed.ident C.pt))) =
      (dualizeInput A C f).transport
        (Signed.pair (Signed.ident Empty) (Signed.pair (Signed.ident C.pt) (inverseDualIso v))) := by
  change IntervalBordism A.pt C.pt at f
  change Signed A.pt B.pt at v
  change (f.transport _).transport _ = (f.transport _).transport _
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys,
    inverseDualIso] at *
  rw [← transport_comp, ← transport_comp]
  apply congrArg f.transport
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    rcases x with x | x
    · change B.normalSign (v.pointEquiv x) * v.weight x = ((A.normalSign x * B.normalSign (v.pointEquiv x))
        * v.weight x) * A.normalSign x
      calc
        _ = (A.normalSign x * A.normalSign x) * (B.normalSign (v.pointEquiv x) * v.weight x) := by
          rw [Int.units_mul_self, one_mul]
        _ = _ := by ac_rfl
    · simp [Signed.comp, Signed.pair, ketPermutation]

theorem dualizeInput_dual_map {A C : SignedPoints} (f : sys.Hom A C) :
    dualizeInput C.dual A.dual (dualHom f) =
      ((dualizeInput A C f).transport
        (Signed.pair (Signed.ident Empty) (Signed.swap C.pt A.pt))).transport
        (Signed.pair (Signed.ident Empty)
          (Signed.pair (Signed.ident A.pt) (eta C))) := by
  change IntervalBordism A.pt C.pt at f
  change (f.transport _).transport _ = ((f.transport _).transport _).transport _
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys, eta] at *
  simp only [← transport_comp]
  apply congrArg f.transport
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    rcases x with x | x <;>
      simp [Signed.comp, Signed.pair, Signed.swap, ketPermutation, dualPermutation,
        Int.units_mul_self]

theorem transport_twist_cancel {α : Type*} (p : IntervalDiagram α) :
    p.transport (Signed.twist α) = p := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · rfl
  · funext x
    change (-1 : ℤˣ) * (-1) * p.gluingData.weight x = p.gluingData.weight x
    rw [Int.units_mul_self, one_mul]
  · rfl

theorem dagger_map {A C : SignedPoints} (f : sys.Hom A C) :
    (dualHom (conjData.conj f)).transport
      (Signed.pair (Signed.inv (rho C)) (Signed.inv (rho A))) = f.dag := by
  change IntervalBordism A.pt C.pt at f
  change (((f.transport (dualPermutation (frame A) (frame C))).dag).transport
    (dualPermutation A.bar.normalSign C.bar.normalSign)).transport _ = f.dag
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys, rho,
    SignedPoints.rho] at *
  rw [IntervalDiagram.dag, reflect_transport]
  simp only [← transport_comp]
  have he : Signed.comp (Signed.pair (Signed.inv (rho C)) (Signed.inv (rho A)))
      (Signed.comp (dualPermutation A.bar.normalSign C.bar.normalSign)
        (Signed.comp (Signed.swap C.pt A.pt) (dualPermutation (frame A) (frame C)))) =
      Signed.comp (Signed.twist (C.pt ⊕ A.pt)) (Signed.swap A.pt C.pt) := by
    dsimp only [rho, SignedPoints.rho, SignedPoints.bar, ops, SignedPoints.dual]
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x) <;> rfl
    · funext x
      rcases x with x | x
      · change (A.gaugeSign x)⁻¹ * (A.normalSign x * (1 * (-(A.gaugeSign x * A.normalSign x)))) = -1 * 1
        simp [mul_comm, mul_left_comm, Int.units_mul_self]
      · change (C.gaugeSign x)⁻¹ * (-C.normalSign x * (1 * (-(-(C.gaugeSign x * C.normalSign x))))) = -1 * 1
        simp [mul_comm, mul_left_comm, Int.units_mul_self]
  dsimp only [rho, SignedPoints.rho, SignedPoints.bar, ops, SignedPoints.dual] at he
  rw [he, transport_comp, transport_twist_cancel]
  rfl

theorem ket_map {A C : SignedPoints} (f : sys.Hom A C) :
    sys.ketBordism A C f =
      (dualizeInput A.bar.dual C (f.transport (Signed.pair (rho A) (Signed.ident C.pt)))).transport
        (Signed.pair (Signed.ident Empty)
          (Signed.pair (Signed.ident C.pt) (Signed.inv (eta A.bar)))) := by
  change IntervalBordism A.pt C.pt at f
  change f.transport (ketPermutation (frame A) C.pt) = ((f.transport _).transport _).transport _
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys, eta, rho] at *
  simp only [← transport_comp]
  apply congrArg f.transport
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    rcases x with x | x <;>
      simp [Signed.comp, Signed.pair, Signed.inv, Signed.ident, ketPermutation, frame,
        SignedPoints.rho, SignedPoints.bar, SignedPoints.dual, mul_comm]

end Wormholes.PinPair.IntervalModel
