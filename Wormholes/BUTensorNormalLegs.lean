module

public import Wormholes.BUGroupedNormal
public import Wormholes.BUTensorLegs

/-!
# Normality of the two tensor legs on ambient Hilbert sums

Group the summands by the fixed boundary label. The gluing operator on
each group is the original arrow at the corresponding auxiliary boundary.
Thus each tensor leg preserves weak-star continuous families.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
  {X X' Y Y' : CBU.{w} bordisms partitionFunction traceFolds}

/-- Act on the first tensor factor with identity on the second sum. -/
def onLeft (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    inclusion.obj (BUSum.tensor disjointUnion X.ambient Y) ⟶ inclusion.obj (BUSum.tensor disjointUnion
      X'.ambient Y) :=
  inclusion.map (BUSum.mapL partialComposition cylinders gluing f.val Y)

/-- Act on the second tensor factor with identity on the first sum. -/
def onRight (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') :
    inclusion.obj (BUSum.tensor disjointUnion X Y.ambient) ⟶ inclusion.obj (BUSum.tensor disjointUnion X
      Y'.ambient) :=
  inclusion.map (BUSum.mapR partialComposition cylinders gluing X g.val)

variable {α : Type*} [TopologicalSpace α]

theorem normal_onLeft (Y : BUSum.{w} bordisms partitionFunction traceFolds) {f : α → (X ⟶ X')}
    (hf : Continuous fun a => weak (f a)) :
    Continuous fun a => weak (onLeft partialComposition cylinders gluing (f a) Y) :=
  normal_grouped (fun v : X ⟶ X' => onLeft partialComposition cylinders gluing v Y)
    (fun A (j : Y.Index) => partialComposition.inputWithRightDual A (Y.summand j))
    (BUSum.groupL partialComposition X.ambient Y) (BUSum.groupL partialComposition X'.ambient Y)
    (fun v => BUSum.mapL_group partialComposition cylinders gluing v.val Y) hf

theorem normal_onRight (X : BUSum.{w} bordisms partitionFunction traceFolds) {g : α → (Y ⟶ Y')}
    (hg : Continuous fun a => weak (g a)) :
    Continuous fun a => weak (onRight partialComposition cylinders gluing X (g a)) :=
  normal_grouped (onRight partialComposition cylinders gluing X (Y := Y) (Y' := Y'))
    (fun A (i : X.Index) => partialComposition.inputWithLeftDual A (X.summand i))
    (BUSum.groupR partialComposition X Y.ambient) (BUSum.groupR partialComposition X Y'.ambient)
    (fun v => BUSum.mapR_group partialComposition cylinders gluing X v.val) hg

end Wormholes.TracePairingData.CBU
