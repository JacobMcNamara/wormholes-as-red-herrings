module

public import Wormholes.BordismConjugationConvention
public import Wormholes.IntervalNormalConjugationLaws

/-!
# The normal-frame comparison implements the coherent Hermitian laws
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

def normalDuality : BordismDuality normalOps where
  dual := SignedPoints.dual
  eta := eta
  inverseDualIso := @inverseDualIso
  dualHom := @dualHom
  dualizeInput := dualizeInput
  dualizeInput_post := bordismDuality.dualizeInput_post
  dualizeInput_pre := bordismDuality.dualizeInput_pre
  dualizeInput_dual := bordismDuality.dualizeInput_dual

def normalCommute (A : SignedPoints) : normalOps.Iso A.dual.bar A.bar.dual := Signed.ident A.pt

theorem normal_doubleRho (A : SignedPoints) :
    normalOps.comp (inverseDualIso (normalCommute A.bar))
      (normalOps.comp (hermitian A.bar.dual) (hermitian A)) =
      normalOps.comp (eta A.bar.bar) (doubleConjugation A) := by
  apply Signed.ext
  · rfl
  · funext i
    change ((-1 * A.normalSign i) * (-1 * A.normalSign i) * 1) * (-1 * -1) = (1 * 1 : ℤˣ)
    simp [Int.units_mul_self]

/-- Both laws involve actual boundary identifications. The second
comparison contains exactly one central deck transformation. -/
def normalHermitianStructure : HermitianConvention normalGeometry where
  toBordismDuality := normalDuality
  doubleConjugation := doubleConjugation
  rho := hermitian
  commute := normalCommute
  rho_twice := normal_doubleRho
  rho_dual := hermitian_dual
  dagger := by
    intro A C f
    change f.dag = ops.post (Signed.inv (hermitian A))
      (ops.pre (Signed.inv (hermitian C)) (dualHom (barMap f)))
    erw [simul_eq]
    exact (dagger_formula f).symm
  ket := by
    intro A C f
    change source.ketBordism A C f =
      ops.post (A := SignedPoints.empty) (B := C.sum A.bar.dual.dual) (C := C.sum A.bar)
        (Signed.pair (Signed.ident C.pt) (Signed.inv (eta A.bar)))
        (dualizeInput A.bar.dual C (ops.pre (hermitian A) f))
    erw [pre_eq]
    exact ket_formula f

theorem normalExchange (f : source.Hom A B) :
    normalOps.post (normalOps.pair (normalOps.ident A.bar) (doubleConjugation B))
      (normalOps.post (normalOps.twistedSwap B A.bar) (source.ketBordism A B f)) =
      source.ketBordism B.bar A.bar (barMap (source.dag f)) :=
  normalHermitianStructure.exchange f

theorem normalTwist (A : SignedPoints) :
    normalOps.comp (normalAction.inv (normalOps.comp (eta A.bar.bar) (doubleConjugation A)))
      (normalOps.comp (inverseDualIso (hermitian A.bar)) (hermitian A)) = Signed.twist A.pt :=
  normalHermitianStructure.twist_from_inverseDualCompRho A

end Wormholes.PinPair.IntervalModel.NormalConjugation
