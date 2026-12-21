module

public import Wormholes.GramMatch
public import Wormholes.MatrixDualizeRightOutput
public import Wormholes.PartialDualityTrace

/-!
# Gram matrices under reindexing, adjoints and partial duality

Reindexing matrices, taking adjoints of both the matrices and the
morphisms, and dualizing a right output preserve agreement of their
Gram matrices.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

open Matrix

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} {I J : Type*} [Fintype I] [Fintype J]

namespace GramMatch

variable {x : X.HSProjector} {s : Set (MatrixMorphismPair X Y I J)}

theorem reindexRows (hs : GramMatch x s) {J' : Type*} [Fintype J'] (e : J' ≃ J) :
    GramMatch x (Y := Y) (I := I) (J := J')
      ((fun p : MatrixMorphismPair X Y I J => (p.1.submatrix e id,p.2)) '' s) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change ((p.1.submatrix e id)ᴴ * q.1.submatrix e id).trace = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  exact hs p hp q hq

theorem reindexCols (hs : GramMatch x s) {I' : Type*} [Fintype I'] (e : I' ≃ I) :
    GramMatch x (Y := Y) (I := I') (J := J)
      ((fun p : MatrixMorphismPair X Y I J => (p.1.submatrix id e,p.2)) '' s) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change ((p.1.submatrix id e)ᴴ * q.1.submatrix id e).trace = _
  rw [Matrix.trace_mul_comm, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, Matrix.trace_mul_comm]
  exact hs p hp q hq

theorem adjoint (hs : GramMatch x s) (cylinders : bordisms.CylinderSemigroup) (y : Y.HSProjector) :
    GramMatch y (Y := X) (I := J) (J := I)
      ((fun p : MatrixMorphismPair X Y I J => (p.1ᴴ,imageDagger partitionFunction traceFolds p.2)) '' s) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change (p.1ᴴᴴ * q.1ᴴ).trace =
    inner ℂ (y.outKet (imageDagger partitionFunction traceFolds p.2))
      (y.outKet (imageDagger partitionFunction traceFolds q.2))
  rw [x.outKet_dagger cylinders y, x.outKet_dagger cylinders y, bordisms.dagger_inner, ← hs p hp q hq,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]

end GramMatch

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {K : Type*} [Fintype K]

def dualizePair (p : MatrixMorphismPair X (symmetricLaws.prod Y V) I (J × K)) :
    MatrixMorphismPair (symmetricLaws.prod X (symmetricLaws.dualObj v)) Y (I × K) J :=
  (matrixDualizeRightOutput I J K p.1, symmetricLaws.dualizeRightOutputEquiv x y v p.2)

theorem dualizePair_match_iff (s : Set (MatrixMorphismPair X (symmetricLaws.prod Y V) I (J × K))) :
    GramMatch (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v))
      (symmetricLaws.dualizePair x y v '' s) ↔
      GramMatch x s := by
  constructor
  · intro h p hp q hq
    have he := h _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    simp only [dualizePair, matrixDualizeRightOutput_pairing, symmetricLaws.dualizeRightOutputEquiv_inner] at he
    exact he
  · rintro h _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    simp only [dualizePair, matrixDualizeRightOutput_pairing, symmetricLaws.dualizeRightOutputEquiv_inner]
    exact h p hp q hq


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
