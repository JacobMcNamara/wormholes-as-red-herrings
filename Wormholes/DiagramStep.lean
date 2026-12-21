module

public import Wormholes.DiagramSlide

/-!
# Paired operations on matrix tests

The two contributions to a real coordinate are adjoint to each other.
To show that their sums commute after removing the null space, we
only have to match the two orders of adding individual factors up
to elementary relations on a single matrix test.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C)

def Matches (x y : MatrixTest E C K) : Prop :=
  ∃ a ∈ diagrams.hom x.label y.label, x.matrix = a.2 * y.matrix ∧
    y.vector = a.1ᴴ.mulVec x.vector

omit [Fintype K] in
theorem Matches.relation {diagrams : MatrixDiagrams E C} {x y : MatrixTest E C K}
    (h : diagrams.Matches x y) : term x - term y ∈ diagrams.relations K := by
  obtain ⟨i,M,v⟩ := x
  obtain ⟨j,N,w⟩ := y
  obtain ⟨a,ha,hM,hw⟩ := h
  change MatrixPair E C i j at a
  change a ∈ diagrams.hom i j at ha
  change M = a.2 * N at hM
  change w = a.1ᴴ.mulVec v at hw
  subst M w
  exact Submodule.subset_span (Elementary.move i j a ha N v)

structure Step (diagrams : MatrixDiagrams E C) (K : Type*) [Fintype K] where
  act : Bool → MatrixTest E C K → MatrixTest E C K
  slide : ∀ x y, diagrams.Slide (act false x) y x (act true y)

namespace Step

variable {diagrams} (A B : diagrams.Step K)

def op : Module.End ℝ (Tests E C K) :=
  Finsupp.linearCombination ℝ (fun x => term (A.act false x) + term (A.act true x))

@[simp] theorem op_term (x : MatrixTest E C K) :
    A.op (term x) = term (A.act false x) + term (A.act true x) := by
  simp [op, term]

theorem symmetric (p q : Tests E C K) :
    diagrams.pairing K (A.op p) q = diagrams.pairing K p (A.op q) := by
  apply diagrams.pairing_eq_of_terms _ _ _ p q
  intro x y
  have rev : diagrams.kernel (A.act true x) y = diagrams.kernel x (A.act false y) := by
    rw [← diagrams.kernel_star y, ← diagrams.kernel_of_slide (A.slide y x), diagrams.kernel_star]
  simp only [op_term, map_add, LinearMap.add_apply, pairing_term, rev,
    diagrams.kernel_of_slide (A.slide x y)]
  exact add_comm _ _

def Interchanges : Prop :=
  ∀ s t x, term (A.act s (B.act t x)) - term (B.act t (A.act s x)) ∈ diagrams.relations K

theorem interchange_of_matches
    (h : ∀ s t x, diagrams.Matches (A.act s (B.act t x)) (B.act t (A.act s x))) :
    A.Interchanges B := fun s t x => (h s t x).relation

theorem commute_pairing (h : A.Interchanges B) (p q : Tests E C K) :
    diagrams.pairing K (A.op (B.op p)) q = diagrams.pairing K (B.op (A.op p)) q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single x r =>
    have he (s t : Bool) :
        diagrams.pairing K (term (A.act s (B.act t x))) q =
        diagrams.pairing K (term (B.act t (A.act s x))) q := by
      have hz := diagrams.relations_zero (h s t x) q
      rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
    have hr : Finsupp.single x r = r • term x := by simp [term]
    rw [hr]
    simp only [map_smul, LinearMap.smul_apply, op_term, map_add, LinearMap.add_apply, he]
    rw [add_add_add_comm]

end Step
end MatrixDiagrams
end Wormholes
