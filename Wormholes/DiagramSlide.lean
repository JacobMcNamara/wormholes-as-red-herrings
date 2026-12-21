module

public import Wormholes.DiagramRelations

/-!
# Equality of two matrix coefficients by duality

Compare the pairings of the two products of morphisms with
each diagram in the first space. For each such test it suffices
to produce a corresponding test in the second space. This avoids
choosing an identification on the full matrix spaces.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C)

/-- A test against diagrams that witnesses equality of two kernel entries.
The reverse witness can depend on the diagram being tested. -/
def Slide (x y u v : MatrixTest E C K) : Prop :=
  ∀ a ∈ diagrams.hom x.label y.label, ∃ b ∈ diagrams.hom u.label v.label,
    star x.vector ⬝ᵥ a.1.mulVec y.vector = star u.vector ⬝ᵥ b.1.mulVec v.vector ∧
    ∀ d ∈ diagrams.hom v.label u.label, ∃ e ∈ diagrams.hom y.label x.label,
      (b.1 * d.1).trace = (a.1 * e.1).trace ∧
      ((x.matrix * y.matrixᴴ) * e.2).trace =
        ((u.matrix * v.matrixᴴ) * d.2).trace

theorem kernel_of_slide {x y u v : MatrixTest E C K} (h : diagrams.Slide x y u v) :
    diagrams.kernel x y = diagrams.kernel u v := by
  let M := x.matrix * y.matrixᴴ
  let N := u.matrix * v.matrixᴴ
  obtain ⟨b,hb,he,ht⟩ := h _ (diagrams.project x.label y.label M).property
  have hproj : b = (diagrams.project u.label v.label N).val := by
    apply diagrams.ext_trace _ _ hb (diagrams.project u.label v.label N).property
    intro d hd
    obtain ⟨e,he',ht₁,ht₂⟩ := ht d hd
    exact ht₁.trans ((diagrams.project_trace _ _ M e he').trans
      (ht₂.trans (diagrams.project_trace _ _ N d hd).symm))
  rw [hproj] at he
  exact he

theorem pairing_symmetric (x y : Tests E C K) :
    diagrams.pairing K x y = diagrams.pairing K y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp,hq]
    | single c s =>
      have he : (diagrams.kernel a c).re = (diagrams.kernel c a).re := by
        rw [← diagrams.kernel_star a c]
        simp
      simp only [pairing, formGram_single_single, he, mul_comm s r]

theorem pairing_eq_of_terms (X Y : Module.End ℝ (Tests E C K))
    (h : ∀ x y, diagrams.pairing K (X (term x)) (term y) = diagrams.pairing K (term x) (Y (term y)))
    (p q : Tests E C K) : diagrams.pairing K (X p) q = diagrams.pairing K p (Y q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp,hq]
    | single c s =>
      have hs (b : MatrixTest E C K) (t : ℝ) : Finsupp.single b t = t • term b := by
        simp [term]
      rw [hs a, hs c]
      simp only [map_smul, LinearMap.smul_apply, h]

end MatrixDiagrams
end Wormholes
