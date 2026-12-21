module

public import Wormholes.StabilizedDuality

/-!
# Dagger and endpoint Hermitian structures in the matching coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint PinPoint.Stable SignModel

namespace Stable

theorem strand_dagger (A B : Point) (e f : Bool) (s : ℤˣ) :
    strand A B (!e) (!f) (-s) =
      (realize (rho B))⁻¹ * strand A B e f s * realize (rho A) := by
  let t : ℤˣ := edgeDualSign (bar A) e * edgeDualSign (bar B) f *
    (-(edgeConjugationSign A e * edgeConjugationSign B f * s))
  have ht : xFlag A * xFlag B * t = -s := by
    dsimp only [t]
    have ha : edgeDualSign (bar A) e = edgeDualSign A e := rfl
    have hb : edgeDualSign (bar B) f = edgeDualSign B f := rfl
    rw [ha, hb]
    unfold edgeConjugationSign
    calc
      _ = -((xFlag A * xFlag A) * (xFlag B * xFlag B) *
          (edgeDualSign A e * edgeDualSign A e) *
          (edgeDualSign B f * edgeDualSign B f) * s) := by
        simp only [neg_mul, mul_neg, neg_neg]
        ac_rfl
      _ = -s := by simp only [Int.units_mul_self, one_mul]
  have hu : signedIso (dual (bar A)) A (xFlag A) = PinPoint.inv (rho A) := by
    rw [← signedIso_inv, signedIso_rho]
  have hv : signedIso (dual (bar B)) B (xFlag B) = PinPoint.inv (rho B) := by
    rw [← signedIso_inv, signedIso_rho]
  have h := strand_relabel (dual (bar A)) A (dual (bar B)) B (!e) (!f) (xFlag A) (xFlag B) t
  rw [ht, hu, hv, realize_inv, realize_inv, _root_.inv_inv] at h
  dsimp only [t] at h
  rw [strand_dual, strand_conjugate] at h
  exact h

end Stable

namespace PointFrames

open Stable IntervalDiagram

theorem bordismEnds_swap_pointData (A B : SignedPoints) (x : A.pt ⊕ B.pt) :
    (bordismEnds B A).pointData (Sum.swap x) = (bordismEnds A B).pointData x := by cases x <;> rfl

theorem encodeBordism_dag_mate (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism B A f.dag).mate (Sum.swap x) = Sum.swap ((encodeBordism A B f).mate x) := by
  exact IntervalGluingData.transport_mate f.gluingData.reflect (Signed.swap A.pt B.pt) x

theorem encodeBordism_dag_label (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) (x : A.pt ⊕ B.pt) :
    (encodeBordism B A f.dag).label (Sum.swap x) =
      (realize (rho ((bordismEnds A B).pointData (f.gluingData.mate x))))⁻¹ * (encodeBordism A B f).label x *
        realize (rho ((bordismEnds A B).pointData x)) := by
  change IntervalBordism A.pt B.pt at f
  have hm : f.dag.gluingData.mate (Sum.swap x) = Sum.swap (f.gluingData.mate x) :=
    encodeBordism_dag_mate A B f x
  have hw : f.dag.gluingData.weight (Sum.swap x) = -f.gluingData.weight x := by
    simpa only [Sum.swap_swap] using IntervalModel.dag_weight f (Sum.swap x)
  change strand ((bordismEnds B A).pointData (Sum.swap x)) ((bordismEnds B A).pointData (f.dag.gluingData.mate
    (Sum.swap x)))
    ((bordismEnds B A).input (Sum.swap x)) ((bordismEnds B A).input (f.dag.gluingData.mate (Sum.swap x)))
    (f.dag.gluingData.weight (Sum.swap x)) = _
  rw [hm, hw, bordismEnds_swap_pointData, bordismEnds_swap_pointData, bordismEnds_swap_input,
    bordismEnds_swap_input]
  exact strand_dagger _ _ _ _ _

@[simp] theorem encodeBordism_dag_circles (A B : SignedPoints) (f : IntervalModel.sys.Hom A B) :
    (encodeBordism B A f.dag).circles = (encodeBordism A B f).circles := rfl

end PointFrames
end Wormholes.PinPair
