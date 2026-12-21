module

public import Wormholes.FoldedAction
public import Wormholes.SimpleMaps
public import Wormholes.SimpleTransfer

/-!
# The common degree-zero object for a family of actions

The objects and their group actions may vary. Take the tensor unit
as the common target. For example, the family may consist of tensor
products of permutation representations.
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
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open Matrix

variable {ι : Type*} {I : ι → Type} {B : ι → Type*}
  [∀ i, Fintype (I i)] [∀ i, Group (B i)]
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {M : ∀ i, MatrixAction (B i) (I i)}
  (a : ∀ i, (X i).TracedAction (M i))
  (T : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj (a i).hsProjector)))
  (resolution : sectors.Resolution (identityProjector partitionFunction traceFolds spatial.empty))

theorem degreeZeroTarget :
    SimpleTarget (E := withTarget Unit (fun i => I i × I i))
      (C := withTarget (resolution.decomposition.Ix cylinders) (fun i => (T i).decomposition.Ix cylinders))
      (fun i => ((M i).leftTensor (I i)).mat)
      (fun i => (symmetricLaws.doubledAction (a i)).matrix cylinders (T i))
      (fun i g => (symmetricLaws.evaluationAction (a i) g).1)
      (simpleMaps (fun i => symmetricLaws.evaluationAction (a i)) cylinders T resolution.decomposition) := by
  refine simpleTarget (fun i => symmetricLaws.doubledAction (a i)) (fun i => symmetricLaws.evaluationAction
    (a i))
    cylinders T resolution.decomposition (symmetricLaws.integralSectorDimensions sectors)
      (emptyRep partitionFunction traceFolds spatial) (spatial.empty_isMinimal partitionFunction traceFolds) ?_
    (by simp) (fun i => symmetricLaws.evaluationAction_match (a i)) ?_ ?_
  · have he := resolution.card_eq_inner cylinders (symmetricLaws.integralSectorDimensions sectors)
      (emptyRep partitionFunction traceFolds spatial)
    change (Fintype.card (resolution.decomposition.Ix cylinders) : ℂ) =
      inner ℂ (spatial.emptyKet partitionFunction) (spatial.emptyKet partitionFunction) at he
    rw [inner_self_eq_norm_sq_to_K, spatial.emptyKet_norm] at he
    norm_num at he ⊢
    exact_mod_cast he.symm
  · exact fun i g h =>
      ⟨g * h,symmetricLaws.evaluationAction_matrix_mul (a i) g h,symmetricLaws.evaluationAction_arrow_comp
        (a i) g h⟩
  · exact fun i g h => ⟨_,symmetricLaws.evaluationAction_scalar (a i) g h⟩

abbrev degreeZeroDiagrams := (symmetricLaws.degreeZeroTarget sectors a T resolution).diagrams

theorem degreeZero_transfer (i) (g : B i) :
    (symmetricLaws.degreeZeroDiagrams sectors a T resolution).transfer none (some i)
      ((T i).decomposition.operator cylinders resolution.decomposition (symmetricLaws.evaluationAction
        (a i) g).2) =
      (matrixKet ((M i).mat g⁻¹))ᴴ :=
  (symmetricLaws.degreeZeroTarget sectors a T resolution).transfer_map i g

theorem degreeZero_cross (i j) (g : B i) (h : B j) :
    (symmetricLaws.degreeZeroDiagrams sectors a T resolution).transfer (some i) (some j)
      ((T j).decomposition.operator cylinders (T i).decomposition
        ((symmetricLaws.evaluationAction (a j) h).2 ≫ imageDagger partitionFunction traceFolds
          (symmetricLaws.evaluationAction (a i) g).2)) =
      matrixKet ((M i).mat g⁻¹) * (matrixKet ((M j).mat h⁻¹))ᴴ := by
  rw [(T j).decomposition.operator_comp cylinders resolution.decomposition (T i).decomposition,
    (T i).decomposition.operator_dagger cylinders resolution.decomposition]
  have he := (symmetricLaws.degreeZeroTarget sectors a T resolution).transfer_cross i j g h
  exact he.trans (congrArg (fun u : Matrix (I i × I i) Unit ℂ =>
    u * (matrixKet ((M j).mat h⁻¹))ᴴ) (Matrix.conjTranspose_conjTranspose _))

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
