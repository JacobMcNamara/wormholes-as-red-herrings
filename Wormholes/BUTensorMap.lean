module

public import Wormholes.BUTensorEntries
public import Wormholes.BUTensorLegLaws

/-!
# The tensor bifunctor on arbitrary Hilbert sums

The two partial gluings commute. Each matrix entry of the bifunctor
is the product of the corresponding two geometric entries. This
characterizes the extension uniquely and proves functoriality without
interchanging any infinite sums.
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

theorem mapR_mapL (f : X ⟶ X') (g : Y ⟶ Y') :
    mapR partialComposition cylinders gluing X g ≫ mapL partialComposition cylinders gluing f Y' =
      mapL partialComposition cylinders gluing f Y ≫ mapR partialComposition cylinders gluing X' g := by
  apply entry_ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, entry_apply, tensorIndex_decEq disjointUnion X Y]
  exact (leftOp_rightOp partialComposition f g A i j k l x).trans
    ((partialComposition.legs_commute partitionFunction traceFolds cylinders gluing (entry f i k).property
      (entry g j l).property A x).trans
      (rightOp_leftOp partialComposition f g A i j k l x).symm)

def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : tensor disjointUnion X Y ⟶ tensor disjointUnion X' Y' :=
  mapR partialComposition cylinders gluing X g ≫ mapL partialComposition cylinders gluing f Y'

theorem tensorMap_alt (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f g = mapL partialComposition cylinders gluing f Y ≫
      mapR partialComposition cylinders gluing X' g :=
  mapR_mapL partialComposition cylinders gluing f g

theorem tensorMap_entry (f : X ⟶ X') (g : Y ⟶ Y')
    (i : X.Index) (j : Y.Index) (k : X'.Index) (l : Y'.Index) :
    (entry (tensorMap partialComposition cylinders gluing f g) (i,j) (k,l)).val =
      partialComposition.product partitionFunction (entry f i k).val (entry g j l).val :=
  by
    funext A
    apply ContinuousLinearMap.ext
    intro x
    rw [entry_apply, tensorIndex_decEq disjointUnion X Y]
    exact leftOp_rightOp partialComposition f g A i j k l x

theorem tensorMap_unique (f : X ⟶ X') (g : Y ⟶ Y') (T : tensor disjointUnion X Y ⟶ tensor disjointUnion X' Y')
    (h : ∀ i j k l, (entry T (i,j) (k,l)).val =
      partialComposition.product partitionFunction (entry f i k).val (entry g j l).val) :
    T = tensorMap partialComposition cylinders gluing f g := by
  apply entry_ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact Subtype.ext ((h i j k l).trans (tensorMap_entry partialComposition cylinders gluing f g i j k l).symm)

theorem tensorMap_norm_le (f : X ⟶ X') (g : Y ⟶ Y') :
    ‖tensorMap partialComposition cylinders gluing f g‖ ≤ ‖f‖ * ‖g‖ :=
  (comp_norm_le _ _).trans (mul_le_mul (mapL_norm_le partialComposition cylinders gluing f Y')
    (mapR_norm_le partialComposition cylinders gluing X g)
    (norm_nonneg _) (norm_nonneg _))

theorem tensorMap_id (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    tensorMap partialComposition cylinders gluing (𝟙 X) (𝟙 Y) = 𝟙 (tensor disjointUnion X Y) := by
  rw [tensorMap, mapR_id, mapL_id, Category.id_comp]

theorem tensorMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap partialComposition cylinders gluing (f ≫ f') (g ≫ g') = tensorMap partialComposition cylinders
      gluing f g ≫ tensorMap partialComposition cylinders gluing f' g' := by
  unfold tensorMap
  rw [mapR_comp, mapL_comp, Category.assoc, ← Category.assoc (mapR partialComposition cylinders gluing X g'),
    mapR_mapL partialComposition cylinders gluing f g', Category.assoc, Category.assoc]

theorem tensorMap_dagger (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (dagger f) (dagger g) = dagger (tensorMap partialComposition
      cylinders gluing f g) := by
  rw [tensorMap_alt, tensorMap, dagger_comp, mapL_dagger, mapR_dagger]

theorem tensorMap_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (f + f') g = tensorMap partialComposition cylinders gluing
      f g + tensorMap partialComposition cylinders gluing f' g := by
  simp only [tensorMap, mapL_add, Preadditive.comp_add]

theorem tensorMap_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f (g + g') = tensorMap partialComposition cylinders gluing
      f g + tensorMap partialComposition cylinders gluing f g' := by
  simp only [tensorMap, mapR_add, Preadditive.add_comp]

theorem tensorMap_smul_left (c : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (c • f) g = c • tensorMap partialComposition cylinders
      gluing f g := by
  rw [tensorMap, tensorMap, mapL_smul, Linear.comp_smul]

theorem tensorMap_smul_right (c : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f (c • g) = c • tensorMap partialComposition cylinders
      gluing f g := by
  rw [tensorMap, tensorMap, mapR_smul, Linear.smul_comp]

end Wormholes.TracePairingData.BUSum
