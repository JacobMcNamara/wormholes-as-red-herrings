module

public import Wormholes.SignAntiunitarySquare
public import Wormholes.SignContractions
public import Wormholes.ConstantCylinderPrescribedSquare

/-!
# An independent obstruction using a single reflected cylinder
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData
universe h

def conjugatePointCylinder : sys.Hom SignedPoints.single.bar SignedPoints.single.bar := Arrow.id _
def reflectedBack : ops.Iso SignedPoints.single.bar SignedPoints.single.bar.bar :=
  Signed.twist SignedPoints.single.pt

theorem reflected_square : ops.comp reflectedBack reflectionIso =
    ops.comp (doubleConjugation SignedPoints.single) (ops.twist SignedPoints.single) :=
  (Signed.comp_ident (Signed.twist SignedPoints.single.pt)).trans
    (Signed.ident_comp (Signed.twist SignedPoints.single.pt)).symm

theorem reflected_cylinder : conjData.conj (ops.post reflectionIso pointCylinder) =
    ops.post reflectedBack conjugatePointCylinder := by
  apply sc_ext
  change SignedPoints.single.ketSign * SignedPoints.single.bar.ketSign *
    (SignedPoints.single.ord.det SignedPoints.single.ord (Signed.ident _) * 1) =
      SignedPoints.single.ord.det SignedPoints.single.ord (Signed.twist _) * 1
  rw [SignedPoints.ketSign_bar, Order.det_ident, one_mul, mul_one, mul_one,
    mul_left_comm, Int.units_mul_self, mul_one]
  exact (Order.det_twist _).symm

theorem shortCylinderContraction : sys.tracePairingData.comp (sys.tracePairingData.dag (ops.insertLeft
    SignedPoints.single pointCylinder
    pointCylinder pointCylinder)) (ops.post (ops.exchangeOuterLeft SignedPoints.single SignedPoints.single.bar)
    (ops.insertLeft SignedPoints.single pointCylinder pointCylinder pointCylinder)) = pointCylinder := by
  apply sc_ext
  let z := sc (ops.insertLeft SignedPoints.single pointCylinder pointCylinder pointCylinder)
  change z * (det (ops.exchangeOuterLeft SignedPoints.single SignedPoints.single.bar) * z) = 1
  rw [det_exchangeOuterLeft, one_mul, Int.units_mul_self]

theorem local_ketBordism :
    ops.post (ops.pair (ops.twist SignedPoints.single) (ops.ident SignedPoints.single.bar))
        (ketBordisms.ketBordism SignedPoints.single SignedPoints.single pointCylinder) =
      ketBordisms.ketBordism SignedPoints.single SignedPoints.single (ops.post (ops.twist SignedPoints.single)
        pointCylinder) := by
  apply sc_ext
  change det (ops.pair (ops.twist SignedPoints.single) (ops.ident SignedPoints.single.bar)) *
      (SignedPoints.single.ketSign * sc pointCylinder) = SignedPoints.single.ketSign * (det
        (ops.twist SignedPoints.single) * sc pointCylinder)
  rw [det_pair, det_ident, mul_one, mul_left_comm]

/-- No global reconstruction theorem or choice of 𝒯̂ enters
this proof. Naturality is used only on one specific morphism. -/
theorem no_involutiveAntiunitary_direct (𝒵 : FunctorialQFT.{h} ops partition) :
    ¬ HasInvolutiveAntiunitary 𝒵 := by
  rintro ⟨T,hn,hi⟩
  refine 𝒵.constantCylinder_no_pair_with_prescribed_square SignedPoints.single pointCylinder
    conjugatePointCylinder
    (fun t _ => cyl_eq _ t) (fun t _ => cyl_eq _ t) shortCylinderContraction local_ketBordism
    thermal_value twist_value (doubleConjugation SignedPoints.single) reflectionIso reflectedBack
    reflected_square (T SignedPoints.single) (T SignedPoints.single.bar) ?_ ?_
  · intro x
    exact (congrArg (fun f => 𝒵.evolution.op f (T SignedPoints.single x)) reflected_cylinder.symm).trans
      (hn _ _)
  · exact fun x => (hi _ x).trans (map_doubleConjugation 𝒵 _ x).symm

end Wormholes.SignModel
