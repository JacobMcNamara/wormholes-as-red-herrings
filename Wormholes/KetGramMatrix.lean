module

public import Wormholes.GramMatrixPartialDuality
public import Wormholes.CupNaturality

/-!
# The ket identification preserves the Gram matrix

For a matrix M ∶ ℂᴵ → ℂᴶ use its entries as a column indexed by
J × I. The inner product of these columns is the Hilbert–Schmidt
inner product of the matrices. Apply (3.31)–(3.32) to the paired
morphisms to obtain the same statement in 𝒞_BU^fd.
-/

@[expose] public noncomputable section

open Matrix CategoryTheory
open scoped Classical Kronecker

namespace Wormholes

/-- The column vector with entries M_{ji}, indexed by (j,i). -/
def matrixKet {I J : Type*} (m : Matrix J I ℂ) : Matrix (J × I) Unit ℂ :=
  fun p _ => m p.1 p.2

theorem matrixKet_pairing {I J : Type*} [Fintype I] [Fintype J]
    (m n : Matrix J I ℂ) :
    ((matrixKet m)ᴴ * matrixKet n).trace = (mᴴ * n).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixKet, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_comm

theorem matrixKet_post {I J K : Type*} [Fintype I] [Fintype J]
    (g : Matrix K J ℂ) (m : Matrix J I ℂ) :
    (g ⊗ₖ (1 : Matrix I I ℂ)) * matrixKet m = matrixKet (g * m) := by
  ext ⟨k, i⟩ u
  simp [Matrix.mul_apply, matrixKet,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
  {I J : Type*} [Fintype I] [Fintype J]

/-- Take the matrix column and the ket of the corresponding morphism. -/
def ketPair (p : MatrixMorphismPair X Y I J) :
    MatrixMorphismPair (identityProjector partitionFunction traceFolds spatial.empty)
      (symmetricLaws.prod Y (symmetricLaws.dualObj x)) Unit (J × I) :=
  (matrixKet p.1, symmetricLaws.ketMorphism x y p.2)

/-- The Gram matrices agree after the ket identification exactly when they agreed before it. -/
theorem ketPair_match_iff (s : Set (MatrixMorphismPair X Y I J)) :
    GramMatch (emptyRep partitionFunction traceFolds spatial) (symmetricLaws.ketPair x y '' s) ↔
      GramMatch x s := by
  constructor
  · intro h p hp q hq
    have he := h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simp only [ketPair, matrixKet_pairing, symmetricLaws.ketMorphism_ket] at he
    exact he.trans ((kets.ketHomUnitary partitionFunction X.obj Y.obj).inner_map_map _ _)
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simp only [ketPair, matrixKet_pairing, symmetricLaws.ketMorphism_ket]
    exact (h p hp q hq).trans ((kets.ketHomUnitary partitionFunction X.obj Y.obj).inner_map_map _ _).symm

end BoundaryOps.SymmetricLaws
end TracePairingData
end Wormholes
