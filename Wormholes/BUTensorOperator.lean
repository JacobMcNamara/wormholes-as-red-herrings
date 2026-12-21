module

public import Wormholes.BUTensorGrouping
public import Wormholes.GroupedOperator
public import Wormholes.BUOperatorMatrix
public import Wormholes.PartialActions

/-!
# Partial gluing on the Hilbert sums of disjoint unions

Group by the index of the unchanged factor and apply the given bounded operator to
each entire remaining sum, using the auxiliary boundary obtained by
partial duality. The uniform norm bound is independent of the number of
summands in the unchanged factor. The matrix entries are the partial gluing operators
when the indices of that factor agree and zero otherwise.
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

def leftOp (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    (tensor disjointUnion X Y).overlapSpace A →L[ℂ]
      (tensor disjointUnion X' Y).overlapSpace A :=
  groupedOp (groupL partialComposition X Y A) (groupL partialComposition X' Y A)
    (fun j => f.val (partialComposition.inputWithRightDual A (Y.summand j))) (fun _ => norm_at_le f _)

def rightOp (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj) :
    (tensor disjointUnion X Y).overlapSpace A →L[ℂ]
      (tensor disjointUnion X Y').overlapSpace A :=
  groupedOp (groupR partialComposition X Y A) (groupR partialComposition X Y' A)
    (fun i => g.val (partialComposition.inputWithLeftDual A (X.summand i))) (fun _ => norm_at_le g _)

theorem leftOp_norm_le (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    ‖leftOp partialComposition f Y A‖ ≤ ‖f‖ :=
  groupedOp_norm_le _ _ _ _ (norm_nonneg _)

theorem rightOp_norm_le (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj) :
    ‖rightOp partialComposition X g A‖ ≤ ‖g‖ :=
  groupedOp_norm_le _ _ _ _ (norm_nonneg _)

theorem leftOp_group (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (j : Y.Index) :
    groupL partialComposition X' Y A (leftOp partialComposition f Y A x) j =
      f.val (partialComposition.inputWithRightDual A (Y.summand j)) (groupL partialComposition X Y A x j) := by
  rw [leftOp, groupedOp_apply]

theorem rightOp_group (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (i : X.Index) :
    groupR partialComposition X Y' A (rightOp partialComposition X g A x) i =
      g.val (partialComposition.inputWithLeftDual A (X.summand i)) (groupR partialComposition X Y A x i) := by
  rw [rightOp, groupedOp_apply]

theorem leftOp_apply (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (i : X'.Index) (j : Y.Index) :
    leftOp partialComposition f Y A x (i,j) =
      (partialComposition.rightOutputUnitary partitionFunction A (X'.summand i) (Y.summand j)).symm
        (f.val (partialComposition.inputWithRightDual A (Y.summand j))
          (groupL partialComposition X Y A x j) i) := by
  rw [← leftOp_group, groupL_apply, LinearIsometryEquiv.symm_apply_apply]

theorem rightOp_apply (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (x : (tensor disjointUnion X Y).overlapSpace A) (i : X.Index) (j : Y'.Index) :
    rightOp partialComposition X g A x (i,j) =
      (partialComposition.leftOutputUnitary partitionFunction A (X.summand i) (Y'.summand j)).symm
        (g.val (partialComposition.inputWithLeftDual A (X.summand i)) (groupR partialComposition X Y A x i)
          j) := by
  rw [← rightOp_group, groupR_apply, LinearIsometryEquiv.symm_apply_apply]

theorem leftOp_same (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (i : X.Index) (k : X'.Index) (j : Y.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    leftOp partialComposition f Y A (lp.single 2 (i,j) x) (k,j) =
      partialComposition.legL partitionFunction (entry f i k).val (Y.summand j) A x := by
  rw [leftOp_apply, groupL_single, lp.single_apply_self, partialComposition.legL_apply, entry_apply]

theorem rightOp_same (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (i : X.Index) (j : Y.Index) (k : Y'.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    rightOp partialComposition X g A (lp.single 2 (i,j) x) (i,k) =
      partialComposition.legR partitionFunction (entry g j k).val (X.summand i) A x := by
  rw [rightOp_apply, groupR_single, lp.single_apply_self, partialComposition.legR_apply, entry_apply]

theorem leftOp_other (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (i : X.Index) (k : X'.Index) (j l : Y.Index) (hj : l ≠ j)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    leftOp partialComposition f Y A (lp.single 2 (i,j) x) (k,l) = 0 := by
  rw [leftOp_apply, groupL_single, lp.single_apply_ne _ _ _ hj, map_zero]
  exact map_zero _

theorem rightOp_other (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (i k : X.Index) (j : Y.Index) (l : Y'.Index) (hi : k ≠ i)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    rightOp partialComposition X g A (lp.single 2 (i,j) x) (k,l) = 0 := by
  rw [rightOp_apply, groupR_single, lp.single_apply_ne _ _ _ hi, map_zero]
  exact map_zero _

end Wormholes.TracePairingData.BUSum
