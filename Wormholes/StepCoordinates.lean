module

public import Wormholes.DiagramStep

/-!
# Real and imaginary coordinates of a paired operation

An adjoint pair can be rescaled by conjugate factors. In particular,
the half-sum and the difference divided by twice the imaginary unit
are symmetric operations. Their exchanges follow from exchanges of
the unscaled operations.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

namespace MatrixTest

abbrev scale (c : ℂ) (x : MatrixTest E C K) : MatrixTest E C K :=
  ⟨x.label, c • x.matrix, x.vector⟩

omit [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K] in
theorem scale_comm (c d : ℂ) (x : MatrixTest E C K) :
    (x.scale d).scale c = (x.scale c).scale d := by
  simp only [scale]
  rw [smul_comm c d x.matrix]

end MatrixTest

namespace MatrixDiagrams

variable {diagrams : MatrixDiagrams E C}

theorem Slide.scale {x y u v : MatrixTest E C K} (h : diagrams.Slide x y u v) (c : ℂ) :
    diagrams.Slide (x.scale c) y u (v.scale (star c)) := by
  intro a ha
  obtain ⟨b,hb,he,ht⟩ := h a ha
  refine ⟨b,hb,he,?_⟩
  intro d hd
  obtain ⟨e,he',ht₁,ht₂⟩ := ht d hd
  refine ⟨e,he',ht₁,?_⟩
  simp only [MatrixTest.scale, Matrix.conjTranspose_smul, star_star]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, ht₂]

omit [Fintype K] in
theorem Matches.scale {x y : MatrixTest E C K} (h : diagrams.Matches x y) (c : ℂ) :
    diagrams.Matches (x.scale c) (y.scale c) := by
  obtain ⟨a,ha,hx,hy⟩ := h
  refine ⟨a,ha,?_,hy⟩
  simp only [MatrixTest.scale, hx]
  rw [Matrix.mul_smul]

namespace Step

variable (A B : diagrams.Step K)

def weighted (c : ℂ) : diagrams.Step K where
  act s x := (A.act s x).scale (if s then star c else c)
  slide x y := (A.slide x y).scale c

def Homogeneous : Prop :=
  ∀ s c x, A.act s (x.scale c) = (A.act s x).scale c

theorem weighted_interchanges (hA : A.Homogeneous) (hB : B.Homogeneous)
    (h : ∀ s t x, diagrams.Matches (A.act s (B.act t x)) (B.act t (A.act s x))) (c d : ℂ) :
    (A.weighted c).Interchanges (B.weighted d) := by
  apply interchange_of_matches
  intro s t x
  simp only [weighted, hA s, hB t]
  rw [MatrixTest.scale_comm (if s then star c else c)]
  exact ((h s t x).scale _).scale _

def coordinate (im : Bool) : diagrams.Step K :=
  A.weighted (if im then -Complex.I / 2 else 1 / 2)

theorem coordinate_interchanges (hA : A.Homogeneous) (hB : B.Homogeneous)
    (h : ∀ s t x, diagrams.Matches (A.act s (B.act t x)) (B.act t (A.act s x))) (i j : Bool) :
    (A.coordinate i).Interchanges (B.coordinate j) :=
  A.weighted_interchanges B hA hB h _ _

end Step
end MatrixDiagrams
end Wormholes
