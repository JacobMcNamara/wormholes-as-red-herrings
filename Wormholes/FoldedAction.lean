module

public import Wormholes.KetGramMatrix
public import Wormholes.DualizedActionEquivariance
public import Wormholes.GramWeights

/-!
# Fully folded actions

A traced action on X gives a family of contractions from X ⊗ X* to the
tensor unit. An arbitrary group element acting on the positive factor
permutes this family. Its pairing is the character of the original action.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

open Matrix
open scoped Kronecker

variable {B I : Type*} [Group B] [Fintype I] {M : MatrixAction B I} (a : X.TracedAction M)

def evaluationAction (g : B) :
    MatrixMorphismPair (symmetricLaws.prod X (symmetricLaws.dualObj a.hsProjector))
      (identityProjector partitionFunction traceFolds spatial.empty) (I × I) Unit :=
  ((matrixKet (M.mat g⁻¹))ᴴ,
    imageDagger partitionFunction traceFolds (symmetricLaws.ketMorphism a.hsProjector a.hsProjector (a.act g⁻¹)))

theorem evaluationAction_match :
    GramMatch (symmetricLaws.prodHSProjector a.hsProjector (symmetricLaws.dualHSProjector a.hsProjector))
      (Set.range (symmetricLaws.evaluationAction a)) := by
  have h := ((symmetricLaws.ketPair_match_iff a.hsProjector a.hsProjector _).mpr
    (a.gramMatch cylinders)).adjoint cylinders (symmetricLaws.prodHSProjector a.hsProjector
      (symmetricLaws.dualHSProjector a.hsProjector))
  rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
  exact h _ ⟨_, ⟨_, ⟨g⁻¹,rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨k⁻¹,rfl⟩, rfl⟩, rfl⟩

theorem evaluationAction_matrix_mul (g h : B) :
    (symmetricLaws.evaluationAction a g).1 * (M.mat h ⊗ₖ (1 : Matrix I I ℂ)) =
      (symmetricLaws.evaluationAction a (g*h)).1 := by
  simp only [evaluationAction, _root_.mul_inv_rev, M.mul, ← matrixKet_post, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, M.dagger, inv_inv]

theorem evaluationAction_arrow_comp (g h : B) :
    symmetricLaws.tensorMap (a.act h) (𝟙 (symmetricLaws.dualObj a.hsProjector)) ≫
      (symmetricLaws.evaluationAction a g).2 =
      (symmetricLaws.evaluationAction a (g*h)).2 := by
  simp only [evaluationAction, _root_.mul_inv_rev, a.mul, ← symmetricLaws.ketMorphism_post a.hsProjector
    a.hsProjector a.hsProjector,
    imageDagger_comp, tensorMap, TensorData.PartialComposition.dagger_tensorHom, a.dagger,
    imageDagger_id, inv_inv]

theorem evaluationAction_scalar (g h : B) :
    (symmetricLaws.evaluationAction a g).1 * (symmetricLaws.evaluationAction a h).1ᴴ =
      (M.mat (g*h⁻¹)).trace • (1 : Matrix Unit Unit ℂ) := by
  have he := matrixKet_pairing (M.mat g⁻¹) (M.mat h⁻¹)
  rw [M.dagger, inv_inv, ← M.mul] at he
  simp only [evaluationAction, Matrix.conjTranspose_conjTranspose, ← he]
  ext i j
  cases i
  cases j
  simp [Matrix.trace]

theorem dual_inner_card :
    inner ℂ (symmetricLaws.dualHSProjector a.hsProjector).ket (symmetricLaws.dualHSProjector a.hsProjector).ket =
      (Fintype.card I : ℂ) := by
  rw [symmetricLaws.dualHSProjector_inner, ← Matrix.trace_one (R := ℂ), ← M.one, a.trace, a.one]
  change _ = inner ℂ a.hsProjector.ket (a.hsProjector.outKet (𝟙 X))
  rw [a.hsProjector.outKet_id cylinders]

def doubledAction :
    (symmetricLaws.prod X (symmetricLaws.dualObj a.hsProjector)).TracedAction (M.leftTensor I) :=
  symmetricLaws.leftTraced a (symmetricLaws.dualHSProjector a.hsProjector) I (symmetricLaws.dual_inner_card a)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
