module

public import Wormholes.PositiveProjection
public import Wormholes.SliceGram
public import Wormholes.RealCompression

/-!
# A positive kernel on matrices and vectors

At each i choose a rectangular matrix M : ℂ^K → ℂ^{Cᵢ} and
a vector v ∈ ℂ^{Eᵢ}. For two such triples (i,M,v), (j,N,w)
the kernel is ⟨v | transfer(M N†) | w⟩. Here `transfer` is
the map of matrices characterized by the trace pairing.
Positivity holds for every finite family of triples, including
repetitions of i. We use this kernel to construct the moments
of the tensorator entries in (9.11).
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

/-- An index (i,M,v) for the kernel below. All M have the same domain ℂ^K. -/
structure MatrixTest {I : Type*} (E C : I → Type*) (K : Type*) where
  label : I
  matrix : Matrix (C label) K ℂ
  vector : E label → ℂ

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C)

def kernel (x y : MatrixTest E C K) : ℂ :=
  star x.vector ⬝ᵥ (diagrams.transfer x.label y.label
    (x.matrix * y.matrixᴴ)).mulVec y.vector

/-- No bound on the number of labels is imposed. Positivity holds on
every finite list of tests, including repeated labels. -/
theorem kernel_positive [Fintype J] (x : J → MatrixTest E C K) :
    (Matrix.of (fun i j => diagrams.kernel (x i) (x j))).PosSemidef := by
  let f := fun j => (x j).label
  let M : Total (fun j => C (f j)) :=
    unslice (V := fun j => C (f j)) (fun i j => (x i).matrix * (x j).matrixᴴ)
  have hm : M.PosSemidef :=
    slice_gram_positive (V := fun j => C (f j)) (fun i => (x i).matrix)
  exact compress_slices (V := fun j => E (f j)) (diagrams.transfer_positive_list f M hm)
    (fun i => (x i).vector)

theorem real_kernel_positive [Fintype J] (x : J → MatrixTest E C K) :
    (Matrix.of (fun i j => (diagrams.kernel (x i) (x j)).re)).PosSemidef :=
  real_positive_matrix (diagrams.kernel_positive x)

theorem kernel_star (x y : MatrixTest E C K) :
    star (diagrams.kernel x y) = diagrams.kernel y x := by
  have h := (diagrams.kernel_positive ![x,y]).isHermitian
  exact congrFun (congrFun h (1 : Fin 2)) (0 : Fin 2)

end MatrixDiagrams
end Wormholes
