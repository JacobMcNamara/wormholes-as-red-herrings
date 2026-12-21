module

public import Wormholes.BUTensorOperator
public import Wormholes.BUNorm

/-!
# Tensoring a morphism of Hilbert sums with an identity

The active entries already belong to the regular double commutant by
the geometric gluing theorem. The other entries are zero. The separate
operator bound on the entire sum lets these entries define a morphism.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
  {X X' X'' Y Y' Y'' : BUSum.{w} bordisms partitionFunction traceFolds}

/-- Matrix compression uses classical decidability on a single index.
The two iterated actions use the product instance. -/
theorem tensorIndex_decEq (disjointUnion : bordisms.TensorData) (X Y : BUSum.{w} bordisms partitionFunction
    traceFolds) :
    (fun a b : (tensor disjointUnion X Y).Index => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (X.Index × Y.Index)) := Subsingleton.elim _ _

include cylinders gluing in
theorem leftOp_entry_mem (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds)
    (a : (tensor disjointUnion X Y).Index) (b : (tensor disjointUnion X' Y).Index) :
    InBicommutant partitionFunction traceFolds (operatorEntry (leftOp partialComposition f Y) a b) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases hj : l = j
  · subst l
    have he : operatorEntry (leftOp partialComposition f Y) (i,j) (k,j) =
        partialComposition.legL partitionFunction (entry f i k).val (Y.summand j) :=
      by
        funext A
        apply ContinuousLinearMap.ext
        intro x
        rw [operatorEntry_apply, tensorIndex_decEq disjointUnion X Y]
        exact leftOp_same partialComposition f Y A i k j x
    rw [he]
    exact partialComposition.legL_inBicommutant partitionFunction traceFolds cylinders gluing
      (entry f i k).property _
  · have he : operatorEntry (leftOp partialComposition f Y) (i,j) (k,l) = 0 :=
      by
        funext A
        apply ContinuousLinearMap.ext
        intro x
        rw [operatorEntry_apply, tensorIndex_decEq disjointUnion X Y]
        exact leftOp_other partialComposition f Y A i k j l hj x
    rw [he]
    exact inBicommutant_zero partitionFunction traceFolds

include cylinders gluing in
theorem rightOp_entry_mem (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y')
    (a : (tensor disjointUnion X Y).Index) (b : (tensor disjointUnion X Y').Index) :
    InBicommutant partitionFunction traceFolds (operatorEntry (rightOp partialComposition X g) a b) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases hi : k = i
  · subst k
    have he : operatorEntry (rightOp partialComposition X g) (i,j) (i,l) =
        partialComposition.legR partitionFunction (entry g j l).val (X.summand i) :=
      by
        funext A
        apply ContinuousLinearMap.ext
        intro x
        rw [operatorEntry_apply, tensorIndex_decEq disjointUnion X Y]
        exact rightOp_same partialComposition X g A i j l x
    rw [he]
    exact partialComposition.legR_inBicommutant partitionFunction traceFolds cylinders gluing
      (entry g j l).property _
  · have he : operatorEntry (rightOp partialComposition X g) (i,j) (k,l) = 0 :=
      by
        funext A
        apply ContinuousLinearMap.ext
        intro x
        rw [operatorEntry_apply, tensorIndex_decEq disjointUnion X Y]
        exact rightOp_other partialComposition X g A i k j l hi x
    rw [he]
    exact inBicommutant_zero partitionFunction traceFolds

def mapL (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) : tensor disjointUnion X Y ⟶
    tensor disjointUnion X' Y :=
  mkOperator (leftOp partialComposition f Y) (leftOp_norm_le partialComposition f Y)
    (leftOp_entry_mem partialComposition cylinders gluing f Y)

def mapR (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') : tensor disjointUnion X Y ⟶
    tensor disjointUnion X Y' :=
  mkOperator (rightOp partialComposition X g) (rightOp_norm_le partialComposition X g)
    (rightOp_entry_mem partialComposition cylinders gluing X g)

theorem mapL_val (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    (mapL partialComposition cylinders gluing f Y).val A = leftOp partialComposition f Y A := rfl

theorem mapR_val (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj) :
    (mapR partialComposition cylinders gluing X g).val A = rightOp partialComposition X g A := rfl

theorem mapL_norm_le (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    ‖mapL partialComposition cylinders gluing f Y‖ ≤ ‖f‖ :=
  norm_le _ (norm_nonneg _) (leftOp_norm_le partialComposition f Y)

theorem mapR_norm_le (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') :
    ‖mapR partialComposition cylinders gluing X g‖ ≤ ‖g‖ :=
  norm_le _ (norm_nonneg _) (rightOp_norm_le partialComposition X g)

theorem mapL_group (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (j : Y.Index) :
    groupL partialComposition X' Y A ((mapL partialComposition cylinders gluing f Y).val A x) j =
      f.val (partialComposition.inputWithRightDual A (Y.summand j)) (groupL partialComposition X Y A x j) :=
  leftOp_group partialComposition f Y A x j

theorem mapR_group (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (i : X.Index) :
    groupR partialComposition X Y' A ((mapR partialComposition cylinders gluing X g).val A x) i =
      g.val (partialComposition.inputWithLeftDual A (X.summand i)) (groupR partialComposition X Y A x i) :=
  rightOp_group partialComposition X g A x i

end Wormholes.TracePairingData.BUSum
