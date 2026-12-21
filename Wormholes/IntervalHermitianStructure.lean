module

public import Wormholes.IntervalDuality
public import Wormholes.IntervalGeometry

/-!
# Duality and the Hermitian structure for signed intervals

In this example `dualizeInput` uses the normal sign at each input of A
to make it an output of A^∨. The Hermitian structure ρ_A supplies the
gauge sign needed to form the ket bordism with output B ⊔ Ā (3.31) and
to express the dagger as in Appendix A. Here we compute with the
original conjugation of this example. See `IntervalNormalConjugation`
for the Pin⁺ identities.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData Bordisms

def bordismDuality : BordismDuality ops where
  dual := SignedPoints.dual
  eta := eta
  inverseDualIso := @inverseDualIso
  dualHom := @dualHom
  dualizeInput := dualizeInput
  dualizeInput_post := by
    intro A B C v f
    exact dualizeInput_post_map v f
  dualizeInput_pre := by
    intro A C B v f
    erw [pre_eq]
    exact dualizeInput_pre_map v f
  dualizeInput_dual := by
    intro A C f
    exact dualizeInput_dual_map f

def hermitianStructure (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar) :
    HermitianStructure (geometryOf m) where
  toBordismDuality := bordismDuality
  inverseDualCompRho := doubleConjugation
  rho := rho
  rho_dual A := A.rho_dual.trans (Signed.ident_comp (Signed.ident A.pt)).symm
  dagger := by
    intro A C f
    change f.dag = ops.post (Signed.inv (rho A))
      (ops.pre (Signed.inv (rho C)) (dualHom (conjData.conj f)))
    erw [simul_eq]
    exact (dagger_map f).symm
  ket := by
    intro A C f
    change sys.ketBordism A C f =
      ops.post (A := SignedPoints.empty) (B := C.sum A.bar.dual.dual) (C := C.sum A.bar)
        (Signed.pair (Signed.ident C.pt) (Signed.inv (eta A.bar)))
        (dualizeInput A.bar.dual C (ops.pre (rho A) f))
    erw [pre_eq]
    exact ket_map f

theorem twice (A : SignedPoints) : ops.double A = ops.comp (doubleConjugation A) (ops.twist A) :=
  (Signed.ident_comp (Signed.twist A.pt)).symm

end Wormholes.PinPair.IntervalModel
