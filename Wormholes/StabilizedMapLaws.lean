module

public import Wormholes.StabilizedMaps
public import Wormholes.StabilizedLabelLaws

/-!
# Boundary isomorphisms and Hermitian structures in coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.PointFrames

open SignModel PinPoint
open scoped Classical

variable (A B : SignedPoints)

theorem encode_bar (f : Signed A.pt B.pt) :
    encode A.bar B.bar (SignedPoints.flipBar (A := A) (B := B) f) = (encode A B f).bar := by
  apply congrArg (@Map.mk A.bar B.bar f.pointEquiv)
  funext i
  change signedIso (atPt A.bar i) (atPt B.bar (f.pointEquiv i)) _ =
    (barIso (signedIso (atPt A i) (atPt B (f.pointEquiv i)) (f.weight i))).reindex _ _
  erw [signedIso_bar,reindex_signed,xFlag_at,xFlag_at,dFlag_at,dFlag_at]
  rfl

theorem encode_dual (f : Signed A.pt B.pt) :
    encode A.dual B.dual (SignedPoints.flipDual (A := A) (B := B) f) = (encode A B f).dual := by
  apply congrArg (@Map.mk A.dual B.dual f.pointEquiv)
  funext i
  change signedIso (atPt A.dual i) (atPt B.dual (f.pointEquiv i)) _ =
    (inverseDualIso (signedIso (atPt A i) (atPt B (f.pointEquiv i)) (f.weight i))).reindex _ _
  erw [signedIso_dual,reindex_signed,dFlag_at,dFlag_at]
  rfl

theorem atPt_bar_dual (i : A.pt) : atPt A.bar.dual i = dual (bar (atPt A i)) := by
  erw [atPt_dual A.bar,atPt_bar]

theorem encode_rho (i : A.pt) :
    (encode A A.bar.dual A.rho).val i =
      (PinPoint.rho (atPt A i)).reindex rfl (atPt_bar_dual A i).symm := by
  rw [← signedIso_rho,reindex_signed,xFlag_at]
  rfl

theorem encode_twist (i : A.pt) :
    (encode A A (Signed.twist A.pt)).val i = twist (atPt A i) :=
  signedIso_twist _

theorem encode_reflection (i : A.pt) :
    (encode A A.bar (Signed.ident A.pt)).val i =
      (reflection (atPt A i)).reindex rfl (atPt_bar A i).symm := by
  rw [← signedIso_reflection,reindex_signed]
  rfl

end Wormholes.PinPair.PointFrames
