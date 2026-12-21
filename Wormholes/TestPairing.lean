module

public import Wormholes.DiagramStep
public import Wormholes.DiagramRelations

/-!
# Real pairings on an arbitrary family of matrix tests

Any family of tests pulls the diagram pairing back to its formal real
combinations. Paired operations are symmetric, and matching the two orders
of individual operations makes their sums commute under this pairing.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical

namespace Wormholes.MatrixDiagrams

variable {I K α : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

/-- Send a finite real combination of labels to its combination of tests. -/
def stateTerms (j : α → MatrixTest E C K) : (α →₀ ℝ) →ₗ[ℝ] Tests E C K :=
  Finsupp.linearCombination ℝ (fun a => term (j a))

omit [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K] in
@[simp] theorem stateTerms_single (j : α → MatrixTest E C K) (a : α) (r : ℝ) :
    stateTerms j (Finsupp.single a r) = r • term (j a) := by
  simp [stateTerms]

/-- Pull back the diagram pairing along an arbitrary indexed family of tests. -/
def statePairing (diagrams : MatrixDiagrams E C) (j : α → MatrixTest E C K) :
    (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ) →ₗ[ℝ] ℝ :=
  (diagrams.pairing K).compl₁₂ (stateTerms j) (stateTerms j)

theorem statePairing_apply (diagrams : MatrixDiagrams E C) (j : α → MatrixTest E C K)
    (p q : α →₀ ℝ) :
    diagrams.statePairing j p q = diagrams.pairing K (stateTerms j p) (stateTerms j q) := rfl

variable (diagrams : MatrixDiagrams E C) (j : α → MatrixTest E C K)

@[simp] theorem statePairing_single (a b : α) :
    diagrams.statePairing j (Finsupp.single a 1) (Finsupp.single b 1) =
      (diagrams.kernel (j a) (j b)).re := by
  simp only [statePairing_apply, stateTerms_single, one_smul, pairing_term]

theorem statePairing_nonneg (p : α →₀ ℝ) : 0 ≤ diagrams.statePairing j p p :=
  diagrams.pairing_nonneg (stateTerms j p)

theorem statePairing_symmetric (p q : α →₀ ℝ) :
    diagrams.statePairing j p q = diagrams.statePairing j q p :=
  diagrams.pairing_symmetric (stateTerms j p) (stateTerms j q)

/-- Add the two contributions assigned to each label. -/
def stateOp (A : Bool → α → α) : Module.End ℝ (α →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    (fun a => Finsupp.single (A false a) 1 + Finsupp.single (A true a) 1)

@[simp] theorem stateOp_single (A : Bool → α → α) (a : α) (r : ℝ) :
    stateOp A (Finsupp.single a r) =
      Finsupp.single (A false a) r + Finsupp.single (A true a) r := by
  simp [stateOp, smul_add]

/-- Two kernel-adjoint contributions define a symmetric real operator. -/
theorem stateOp_symmetric (A : Bool → α → α)
    (ha : ∀ a b, diagrams.kernel (j (A false a)) (j b) =
      diagrams.kernel (j a) (j (A true b))) (p q : α →₀ ℝ) :
    diagrams.statePairing j (stateOp A p) q = diagrams.statePairing j p (stateOp A q) := by
  have hb (a b : α) : diagrams.kernel (j (A true a)) (j b) =
      diagrams.kernel (j a) (j (A false b)) := by
    rw [← diagrams.kernel_star (j b) (j (A true a)), ← ha b a, diagrams.kernel_star]
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single a r =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single b s =>
      have hr : Finsupp.single a r = r • Finsupp.single a 1 := by simp
      have hs : Finsupp.single b s = s • Finsupp.single b 1 := by simp
      rw [hr, hs]
      simp only [map_smul, LinearMap.smul_apply, stateOp_single,
        map_add, LinearMap.add_apply, statePairing_single, ha a b, hb a b]
      ring

/-- Matching each ordering of the individual contributions gives commutation
after pairing against every formal state. -/
theorem stateOp_interchange (A B : Bool → α → α)
    (hc : ∀ s t a, diagrams.Matches (j (A s (B t a))) (j (B t (A s a))))
    (p q : α →₀ ℝ) :
    diagrams.statePairing j (stateOp A (stateOp B p)) q =
      diagrams.statePairing j (stateOp B (stateOp A p)) q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single a r =>
    have he (s t : Bool) :
        diagrams.statePairing j (Finsupp.single (A s (B t a)) 1) q =
          diagrams.statePairing j (Finsupp.single (B t (A s a)) 1) q := by
      have hz := diagrams.relations_zero (hc s t a).relation (stateTerms j q)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
      simpa only [statePairing_apply, stateTerms_single, one_smul] using hz
    have hr : Finsupp.single a r = r • Finsupp.single a 1 := by simp
    rw [hr]
    simp only [map_smul, LinearMap.smul_apply, stateOp_single,
      map_add, LinearMap.add_apply, he]
    rw [add_add_add_comm]

end Wormholes.MatrixDiagrams
