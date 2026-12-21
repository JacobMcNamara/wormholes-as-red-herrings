module

public import Wormholes.BUTensorOperator
public import Wormholes.TensorMultipliers

/-!
# Matrix entries of the two partial gluing composites

A vector supported on one ordered pair retains its first index under
the right action and its second index under the left action. Grouping
by the other coordinate then reads off the second matrix entry directly.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BUSum

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition)
  {X X' Y Y' : BUSum.{w} bordisms partitionFunction traceFolds}

theorem groupL_rightOp_single (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (A : Obj)
    (i : X.Index) (j : Y.Index) (l : Y'.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    groupL partialComposition X Y' A (rightOp partialComposition X g A (lp.single 2 (i,j) x)) l =
      lp.single 2 i (partialComposition.rightOutputUnitary partitionFunction A (X.summand i) (Y'.summand l)
        (partialComposition.legR partitionFunction (entry g j l).val (X.summand i) A x)) := by
  apply lp.ext
  funext p
  by_cases hp : p = i
  · subst p
    rw [groupL_apply, rightOp_same, lp.single_apply_self]
  · rw [groupL_apply, rightOp_other partialComposition X g A i p j l hp, map_zero,
      lp.single_apply_ne _ _ _ hp]

theorem groupR_leftOp_single (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (i : X.Index) (j : Y.Index) (k : X'.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    groupR partialComposition X' Y A (leftOp partialComposition f Y A (lp.single 2 (i,j) x)) k =
      lp.single 2 j (partialComposition.leftOutputUnitary partitionFunction A (X'.summand k) (Y.summand j)
        (partialComposition.legL partitionFunction (entry f i k).val (Y.summand j) A x)) := by
  apply lp.ext
  funext p
  by_cases hp : p = j
  · subst p
    rw [groupR_apply, leftOp_same, lp.single_apply_self]
  · rw [groupR_apply, leftOp_other partialComposition f Y A i k j p hp, map_zero,
      lp.single_apply_ne _ _ _ hp]

/-- The right action followed by the left action on a single input coordinate. -/
theorem leftOp_rightOp (f : X ⟶ X') (g : Y ⟶ Y') (A : Obj)
    (i : X.Index) (j : Y.Index) (k : X'.Index) (l : Y'.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    leftOp partialComposition f Y' A (rightOp partialComposition X g A (lp.single 2 (i,j) x)) (k,l) =
      partialComposition.legL partitionFunction (entry f i k).val (Y'.summand l) A
        (partialComposition.legR partitionFunction (entry g j l).val (X.summand i) A x) := by
  rw [leftOp_apply, groupL_rightOp_single, partialComposition.legL_apply, entry_apply f i k]

/-- The same input and output indices with the order of actions reversed. -/
theorem rightOp_leftOp (f : X ⟶ X') (g : Y ⟶ Y') (A : Obj)
    (i : X.Index) (j : Y.Index) (k : X'.Index) (l : Y'.Index)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj (X.summand i) (Y.summand j))) :
    rightOp partialComposition X' g A (leftOp partialComposition f Y A (lp.single 2 (i,j) x)) (k,l) =
      partialComposition.legR partitionFunction (entry g j l).val (X'.summand k) A
        (partialComposition.legL partitionFunction (entry f i k).val (Y.summand j) A x) := by
  rw [rightOp_apply, groupR_leftOp_single, partialComposition.legR_apply, entry_apply g j l]

end Wormholes.TracePairingData.BUSum
