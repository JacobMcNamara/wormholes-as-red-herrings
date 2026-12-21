module

public import Wormholes.StabilizedObjects
public import Wormholes.StabilizedLabel
public import Wormholes.SignLabels

/-!
# All normal-preserving point maps and their signed coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.PointFrames

open SignModel PinPoint
open scoped Classical

@[simp] theorem xFlag_at (A : SignedPoints) (i : A.pt) : xFlag (atPt A i) = A.gaugeSign i :=
  bit.symm_apply_apply _

@[simp] theorem dFlag_at (A : SignedPoints) (i : A.pt) : dFlag (atPt A i) = A.normalSign i :=
  bit.symm_apply_apply _

def encode (A B : SignedPoints) (f : Signed A.pt B.pt) : Map A B :=
  ⟨f.pointEquiv,fun i => signedIso (atPt A i) (atPt B (f.pointEquiv i)) (f.weight i)⟩

def decode {A B : SignedPoints} (g : Map A B) : Signed A.pt B.pt :=
  ⟨g.pointEquiv,fun i => (signedIso (atPt A i) (atPt B (g.pointEquiv i))).symm (g.val i)⟩

def mapEquiv (A B : SignedPoints) : Signed A.pt B.pt ≃ Map A B where
  toFun := encode A B
  invFun := decode
  left_inv f := by
    apply Signed.ext
    · rfl
    · funext i
      exact Equiv.symm_apply_apply _ _
  right_inv := by
    rintro ⟨e,v⟩
    apply congrArg (Map.mk e)
    funext i
    exact Equiv.apply_symm_apply _ _

theorem encode_id (A : SignedPoints) : encode A A (Signed.ident A.pt) = Map.id A := by
  apply congrArg (Map.mk (Equiv.refl A.pt))
  funext i
  exact signedIso_one _

theorem encode_comp (A B C : SignedPoints) (g : Signed B.pt C.pt) (f : Signed A.pt B.pt) :
    encode A C (Signed.comp g f) = Map.comp (encode B C g) (encode A B f) := by
  apply congrArg (Map.mk (f.pointEquiv.trans g.pointEquiv))
  funext i
  exact (signedIso_comp _ _ _ _ _).symm

theorem reindex_signed {A B C D : Point} (s : ℤˣ) (h : A = C) (k : B = D) :
    (signedIso A B s).reindex h k = signedIso C D s := by
  subst C D
  rfl

end Wormholes.PinPair.PointFrames
