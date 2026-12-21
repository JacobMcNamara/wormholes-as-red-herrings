module

public import Wormholes.DiagramBimodule
public import Wormholes.PositiveProjection

/-! # Actions on the transferred matrix -/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C) {i j k : I}

theorem transfer_identity (i : I) : diagrams.transfer i i 1 = 1 :=
  diagrams.transfer_pair i i (1,1) (diagrams.identity i)

theorem transfer_mul_left (a : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j)
    (M : Matrix (C j) (C k) ℂ) :
    diagrams.transfer i k (a.2 * M) = a.1 * diagrams.transfer j k M := by
  change (diagrams.project _ _ _).val.1 = _
  rw [diagrams.project_left a ha]
  rfl

theorem transfer_mul_right (M : Matrix (C i) (C j) ℂ)
    (a : MatrixPair E C j k) (ha : a ∈ diagrams.hom j k) :
    diagrams.transfer i k (M * a.2) = diagrams.transfer i j M * a.1 := by
  change (diagrams.project _ _ _).val.1 = _
  rw [diagrams.project_right M a ha]
  rfl

end MatrixDiagrams
end Wormholes
