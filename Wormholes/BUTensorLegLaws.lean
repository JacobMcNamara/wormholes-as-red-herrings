module

public import Wormholes.BUTensorLegs

/-!
# Algebra of the two partial tensor actions

In the coordinates indexed by the unchanged boundary, each action is
the given morphism at the auxiliary boundary obtained by partial duality. These coordinates
detect equality and carry the adjoint to the family of adjoints.
-/

@[expose] public noncomputable section

open CategoryTheory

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

private theorem groupL_ext {f g : tensor disjointUnion X Y ⟶ tensor disjointUnion X' Y}
    (h : ∀ A x j, groupL partialComposition X' Y A (f.val A x) j = groupL partialComposition X' Y A
      (g.val A x) j) :
    f = g :=
  arrow_ext fun A x => (groupL partialComposition X' Y A).injective (lp.ext (funext (h A x)))

private theorem groupR_ext {f g : tensor disjointUnion X Y ⟶ tensor disjointUnion X Y'}
    (h : ∀ A x i, groupR partialComposition X Y' A (f.val A x) i = groupR partialComposition X Y' A
      (g.val A x) i) :
    f = g :=
  arrow_ext fun A x => (groupR partialComposition X Y' A).injective (lp.ext (funext (h A x)))

theorem mapL_id (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapL partialComposition cylinders gluing (𝟙 X) Y = 𝟙 (tensor disjointUnion X Y) := by
  apply groupL_ext partialComposition
  intro A x j
  rw [mapL_group, id_apply, id_apply]

theorem mapR_id (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapR partialComposition cylinders gluing X (𝟙 Y) = 𝟙 (tensor disjointUnion X Y) := by
  apply groupR_ext partialComposition
  intro A x i
  rw [mapR_group, id_apply, id_apply]

theorem mapL_comp (f : X ⟶ X') (g : X' ⟶ X'') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapL partialComposition cylinders gluing (f ≫ g) Y = mapL partialComposition cylinders gluing f Y ≫
      mapL partialComposition cylinders gluing g Y := by
  apply groupL_ext partialComposition
  intro A x j
  simp only [mapL_group, comp_apply]

theorem mapR_comp (X : BUSum.{w} bordisms partitionFunction traceFolds) (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    mapR partialComposition cylinders gluing X (f ≫ g) = mapR partialComposition cylinders gluing X f ≫
      mapR partialComposition cylinders gluing X g := by
  apply groupR_ext partialComposition
  intro A x i
  simp only [mapR_group, comp_apply]

theorem mapL_dagger (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapL partialComposition cylinders gluing (dagger f) Y = dagger (mapL partialComposition cylinders gluing
      f Y) := by
  apply groupL_ext partialComposition
  intro A x j
  rw [mapL_group, dagger_apply, dagger_apply, mapL_val, leftOp, groupedOp_adjoint_apply]

theorem mapR_dagger (X : BUSum.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') :
    mapR partialComposition cylinders gluing X (dagger g) = dagger (mapR partialComposition cylinders gluing
      X g) := by
  apply groupR_ext partialComposition
  intro A x i
  rw [mapR_group, dagger_apply, dagger_apply, mapR_val, rightOp, groupedOp_adjoint_apply]

private theorem sum_add_eval (f g : X ⟶ Y) (A : Obj) (x : X.overlapSpace A) :
    (f + g).val A x = f.val A x + g.val A x := rfl

private theorem sum_smul_eval (c : ℂ) (f : X ⟶ Y) (A : Obj) (x : X.overlapSpace A) :
    (c • f).val A x = c • f.val A x := rfl

theorem mapL_add (f f' : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapL partialComposition cylinders gluing (f + f') Y = mapL partialComposition cylinders gluing f Y +
      mapL partialComposition cylinders gluing f' Y := by
  apply groupL_ext partialComposition
  intro A x j
  rw [sum_add_eval, map_add, lp.coeFn_add, Pi.add_apply, mapL_group, mapL_group, mapL_group,
    sum_add_eval]

theorem mapR_add (X : BUSum.{w} bordisms partitionFunction traceFolds) (g g' : Y ⟶ Y') :
    mapR partialComposition cylinders gluing X (g + g') = mapR partialComposition cylinders gluing X g +
      mapR partialComposition cylinders gluing X g' := by
  apply groupR_ext partialComposition
  intro A x i
  rw [sum_add_eval, map_add, lp.coeFn_add, Pi.add_apply, mapR_group, mapR_group, mapR_group,
    sum_add_eval]

theorem mapL_smul (c : ℂ) (f : X ⟶ X') (Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    mapL partialComposition cylinders gluing (c • f) Y = c • mapL partialComposition cylinders gluing f Y := by
  apply groupL_ext partialComposition
  intro A x j
  rw [sum_smul_eval, map_smul, lp.coeFn_smul, Pi.smul_apply, mapL_group, mapL_group, sum_smul_eval]

theorem mapR_smul (X : BUSum.{w} bordisms partitionFunction traceFolds) (c : ℂ) (g : Y ⟶ Y') :
    mapR partialComposition cylinders gluing X (c • g) = c • mapR partialComposition cylinders gluing X g := by
  apply groupR_ext partialComposition
  intro A x i
  rw [sum_smul_eval, map_smul, lp.coeFn_smul, Pi.smul_apply, mapR_group, mapR_group, sum_smul_eval]

end Wormholes.TracePairingData.BUSum
