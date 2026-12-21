module

public import Wormholes.DualizedAction

/-!
# Equivariance under Frobenius reciprocity

Precomposition by an action on X becomes precomposition by
the same action tensored with 1_{V̄} under the identification
of Hom(X, Y ⊔ V) with Hom(X ⊔ V̄, Y). We prove this both on
matrices and on morphisms between projector images.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Right multiplication commutes with duality with an identity
on the index moved to the input. -/
theorem matrixDualizeRightOutput_mul_kronecker_one {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix (J × K) I ℂ) (B : Matrix I I ℂ) :
    matrixDualizeRightOutput I J K (A * B) =
      matrixDualizeRightOutput I J K A * (B ⊗ₖ (1 : Matrix K K ℂ)) := by
  ext j ⟨i, k⟩
  simp [matrixDualizeRightOutput_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite]

namespace MatrixAction

variable {B I : Type*} [Group B] [Fintype I]

/-- Extend a matrix action trivially on a second tensor factor. -/
def leftTensor (M : MatrixAction B I) (K : Type*) [Fintype K] :
    MatrixAction B (I × K) where
  mat g := M.mat g ⊗ₖ (1 : Matrix K K ℂ)
  one := by
    rw [M.one, Matrix.one_kronecker_one]
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  mul g h := by
    rw [M.mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  dagger g := by
    rw [Matrix.conjTranspose_kronecker, M.dagger, Matrix.conjTranspose_one]

@[simp] theorem leftTensor_mat (M : MatrixAction B I) (K : Type*) [Fintype K] (g : B) :
    (M.leftTensor K).mat g = M.mat g ⊗ₖ (1 : Matrix K K ℂ) := rfl

end MatrixAction

namespace TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds}
  {B I J : Type*} [Group B] [Fintype I] [Fintype J]
  {M : MatrixAction B I}

/-- A traced action on the left factor, with the identity on a represented
right factor of the specified integer dimension. -/
def leftTraced (a : X.TracedAction M) (v : V.HSProjector) (K : Type*) [Fintype K]
    (hv : inner ℂ v.ket v.ket = (Fintype.card K : ℂ)) :
    (symmetricLaws.prod X V).TracedAction (M.leftTensor K) where
  hsProjector := symmetricLaws.prodHSProjector a.hsProjector v
  act g := symmetricLaws.tensorMap (a.act g) (𝟙 V)
  one := by rw [a.one]; rfl
  mul g h := by
    rw [a.mul]
    simpa only [Category.id_comp] using
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (a.act h) (𝟙 V) (a.act g) (𝟙 V)
  dagger g := by
    change imageDagger partitionFunction traceFolds
      (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (a.act g) (𝟙 V)) = _
    rw [TensorData.PartialComposition.dagger_tensorHom, a.dagger, imageDagger_id]
  trace g := by
    change (M.mat g ⊗ₖ (1 : Matrix K K ℂ)).trace =
      inner ℂ (disjointUnion.tensor partitionFunction _ _ _ _ a.hsProjector.ket v.ket)
        ((symmetricLaws.prodHSProjector a.hsProjector v).outKet (symmetricLaws.tensorMap (a.act g) (𝟙 V)))
    rw [symmetricLaws.outKet_tensor a.hsProjector v, v.outKet_id cylinders, disjointUnion.tensor_inner,
      Matrix.trace_kronecker, Matrix.trace_one, a.trace, hv]
    rfl

@[simp] theorem leftTraced_act (a : X.TracedAction M) (v : V.HSProjector)
    (K : Type*) [Fintype K] (hv : inner ℂ v.ket v.ket = (Fintype.card K : ℂ)) (g : B) :
    (symmetricLaws.leftTraced a v K hv).act g = symmetricLaws.tensorMap (a.act g) (𝟙 V) := rfl

@[simp] theorem leftTraced_hsProjector (a : X.TracedAction M) (v : V.HSProjector)
    (K : Type*) [Fintype K] (hv : inner ℂ v.ket v.ket = (Fintype.card K : ℂ)) :
    (symmetricLaws.leftTraced a v K hv).hsProjector = symmetricLaws.prodHSProjector a.hsProjector v := rfl

variable {K : Type*} [Fintype K]
  (y : Y.HSProjector) (v : V.HSProjector)
  (a : (symmetricLaws.prod Y V).TracedAction M) (e : J × K ≃ I)

/-- The matrix component of the action after applying duality intertwines right multiplication. -/
theorem dualizedAction_matrix_mul (g h : B) :
    (symmetricLaws.dualizedAction y v a e g).1 * (M.mat h ⊗ₖ (1 : Matrix K K ℂ)) =
      (symmetricLaws.dualizedAction y v a e (g * h)).1 := by
  change matrixDualizeRightOutput I J K ((M.mat g).submatrix e id) *
    (M.mat h ⊗ₖ (1 : Matrix K K ℂ)) =
      matrixDualizeRightOutput I J K ((M.mat (g * h)).submatrix e id)
  rw [M.mul, Matrix.submatrix_mul _ _ e id id Function.bijective_id,
    Matrix.submatrix_id_id]
  exact (matrixDualizeRightOutput_mul_kronecker_one _ _).symm

omit [Fintype J] [Fintype K] in
/-- The arrow component of the action after applying duality intertwines precomposition
by the original action tensored with the identity on the dual factor. -/
theorem dualizedAction_arrow_comp (g h : B) :
    symmetricLaws.tensorMap (a.act h) (𝟙 (symmetricLaws.dualObj v)) ≫
      (symmetricLaws.dualizedAction y v a e g).2 =
      (symmetricLaws.dualizedAction y v a e (g * h)).2 := by
  change symmetricLaws.tensorMap (a.act h) (𝟙 (symmetricLaws.dualObj v)) ≫
    symmetricLaws.dualizeRightOutputEquiv a.hsProjector y v (a.act g) =
      symmetricLaws.dualizeRightOutputEquiv a.hsProjector y v (a.act (g * h))
  rw [a.mul]
  have hn := symmetricLaws.dualizeRightOutputEquiv_natural a.hsProjector y v a.hsProjector y
    (a.act h) (a.act g) (𝟙 Y) (𝟙 V)
  simpa only [symmetricLaws.dualEndHom_id, tensorMap, TensorData.PartialComposition.tensorHom_id,
    Category.comp_id] using hn.symm

end TracePairingData.BoundaryOps.SymmetricLaws
end Wormholes
