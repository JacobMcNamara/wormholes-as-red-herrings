module

public import Wormholes.DiagramSpan

/-!
# Diagrams factored through a common target

Fix a collection of maps closed under composition. We form pairs
of maps with common target and take the adjoint on one side. To
compose these new diagrams it suffices to reverse each pair with
common source into a linear combination of pairs with common target.
The trace condition reduces to comparing inner products.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

variable {I : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

namespace MatrixPair

variable {i j k : I}

def adj (a : MatrixPair E C i j) : MatrixPair E C j i := (a.1ᴴ,a.2ᴴ)

def mul (a : MatrixPair E C i j) (b : MatrixPair E C j k) : MatrixPair E C i k :=
  (a.1 * b.1,a.2 * b.2)

end MatrixPair

namespace MatrixDiagrams

variable (s : ∀ i j, Set (MatrixPair E C i j))

def through (i j : I) : Set (MatrixPair E C i j) :=
  {p | ∃ k, ∃ a ∈ s k i, ∃ b ∈ s k j, p = MatrixPair.mul (MatrixPair.adj a) b}

structure Contractions : Prop where
  identity : ∀ i, (1,1) ∈ s i i
  comp : ∀ {i j k} (a : MatrixPair E C i j) (b : MatrixPair E C j k),
    a ∈ s i j → b ∈ s j k → MatrixPair.mul a b ∈ s i k
  reduce : ∀ {i j k} (a : MatrixPair E C i k) (b : MatrixPair E C j k),
    a ∈ s i k → b ∈ s j k →
      MatrixPair.mul a (MatrixPair.adj b) ∈ Submodule.span ℂ (through s i j)
  gram : ∀ {i j} (a b : MatrixPair E C i j), a ∈ s i j → b ∈ s i j →
    (a.1ᴴ * b.1).trace = (a.2ᴴ * b.2).trace

namespace Contractions

variable {s} (H : Contractions s) {i j k l : I}

include H in
theorem down (a : MatrixPair E C i j) (ha : a ∈ s i j) : a ∈ through s i j := by
  refine ⟨i,_,H.identity i,a,ha,?_⟩
  simp [MatrixPair.mul, MatrixPair.adj]

include H in
theorem sandwich (a : MatrixPair E C k i) (b : MatrixPair E C l j)
    (ha : a ∈ s k i) (hb : b ∈ s l j) (m : MatrixPair E C k l)
    (hm : m ∈ Submodule.span ℂ (through s k l)) :
    (a.1ᴴ * m.1 * b.1,a.2ᴴ * m.2 * b.2) ∈ Submodule.span ℂ (through s i j) := by
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v,c,hc,d,hd,rfl⟩ := hp
    apply Submodule.subset_span
    refine ⟨v,_,H.comp c a hc ha,_,H.comp d b hd hb,?_⟩
    simp [MatrixPair.mul, MatrixPair.adj, Matrix.mul_assoc]
  | zero => simp; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa [Matrix.mul_add, Matrix.add_mul] using (Submodule.span ℂ (through s i j)).add_mem hx hy
  | smul c x _ hx =>
    simpa [Matrix.mul_smul, Matrix.smul_mul] using
      (Submodule.span ℂ (through s i j)).smul_mem c hx

def diagrams : MatrixDiagrams E C := by
  refine ofGenerators (through s) ?_ ?_ ?_ ?_
  · exact fun i => Submodule.subset_span (H.down _ (H.identity i))
  · rintro i j _ ⟨k,a,ha,b,hb,rfl⟩
    apply Submodule.subset_span
    refine ⟨k,b,hb,a,ha,?_⟩
    simp [MatrixPair.mul, MatrixPair.adj]
  · rintro i j k _ _ ⟨l,a,ha,b,hb,rfl⟩ ⟨m,c,hc,d,hd,rfl⟩
    simpa [MatrixPair.mul, MatrixPair.adj, Matrix.mul_assoc] using
      H.sandwich a d ha hd _ (H.reduce b c hb hc)
  · rintro i _ ⟨k,a,ha,b,hb,rfl⟩
    exact H.gram a b ha hb

theorem member (a : MatrixPair E C i j) (ha : a ∈ s i j) :
    a ∈ H.diagrams.hom i j :=
  Submodule.subset_span (H.down _ ha)

end Contractions
end MatrixDiagrams
end Wormholes
