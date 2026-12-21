module

public import Wormholes.BUTensorMap
public import Wormholes.BUCornerGeneration
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Disjoint union on the projection completion

The tensor product of two projection images is the image of the product
of their projections. Simultaneous functoriality of the two leg actions
gives the two support equations for every tensor of morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
  {X X' X'' Y Y' Y'' : CBU.{w} bordisms partitionFunction traceFolds}

/-- Disjoint union of two arbitrary objects of the baby universe category. -/
def tensor (X Y : CBU.{w} bordisms partitionFunction traceFolds) : CBU.{w} bordisms partitionFunction
    traceFolds where
  ambient := BUSum.tensor disjointUnion X.ambient Y.ambient
  projector := BUSum.tensorMap partialComposition cylinders gluing X.projector Y.projector
  idempotent := by rw [← BUSum.tensorMap_comp, X.idempotent, Y.idempotent]
  self := by rw [← BUSum.tensorMap_dagger, X.self, Y.self]

theorem tensor_support (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensor partialComposition cylinders gluing X Y).projector = BUSum.tensorMap partialComposition cylinders
      gluing X.projector Y.projector := rfl

/-- The disjoint union on supported morphisms. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor partialComposition cylinders gluing X Y ⟶ tensor partialComposition cylinders gluing X' Y' := by
  refine ⟨BUSum.tensorMap partialComposition cylinders gluing f.val g.val, ?_, ?_⟩
  · change BUSum.tensorMap partialComposition cylinders gluing X.projector Y.projector ≫
      BUSum.tensorMap partialComposition cylinders gluing f.val g.val = _
    rw [← BUSum.tensorMap_comp, source_support, source_support]
  · change BUSum.tensorMap partialComposition cylinders gluing f.val g.val ≫
      BUSum.tensorMap partialComposition cylinders gluing X'.projector Y'.projector = _
    rw [← BUSum.tensorMap_comp, target_support, target_support]

theorem tensorMap_val (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorMap partialComposition cylinders gluing f g).val = BUSum.tensorMap partialComposition cylinders
      gluing f.val g.val := rfl

theorem tensorMap_id (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    tensorMap partialComposition cylinders gluing (𝟙 X) (𝟙 Y) = 𝟙 (tensor partialComposition cylinders gluing
      X Y) := rfl

theorem tensorMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap partialComposition cylinders gluing (f ≫ f') (g ≫ g') = tensorMap partialComposition cylinders
      gluing f g ≫ tensorMap partialComposition cylinders gluing f' g' :=
  hom_ext (BUSum.tensorMap_comp partialComposition cylinders gluing f.val g.val f'.val g'.val)

theorem tensorMap_dagger (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (dagger f) (dagger g) = dagger (tensorMap partialComposition
      cylinders gluing f g) :=
  hom_ext (BUSum.tensorMap_dagger partialComposition cylinders gluing f.val g.val)

theorem tensorMap_norm_le (f : X ⟶ X') (g : Y ⟶ Y') :
    ‖tensorMap partialComposition cylinders gluing f g‖ ≤ ‖f‖ * ‖g‖ :=
  BUSum.tensorMap_norm_le partialComposition cylinders gluing f.val g.val

theorem tensorMap_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (f + f') g = tensorMap partialComposition cylinders gluing
      f g + tensorMap partialComposition cylinders gluing f' g :=
  hom_ext (BUSum.tensorMap_add_left partialComposition cylinders gluing f.val f'.val g.val)

theorem tensorMap_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f (g + g') = tensorMap partialComposition cylinders gluing
      f g + tensorMap partialComposition cylinders gluing f g' :=
  hom_ext (BUSum.tensorMap_add_right partialComposition cylinders gluing f.val g.val g'.val)

theorem tensorMap_smul_left (c : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (c • f) g = c • tensorMap partialComposition cylinders
      gluing f g :=
  hom_ext (BUSum.tensorMap_smul_left partialComposition cylinders gluing c f.val g.val)

theorem tensorMap_smul_right (c : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f (c • g) = c • tensorMap partialComposition cylinders
      gluing f g :=
  hom_ext (BUSum.tensorMap_smul_right partialComposition cylinders gluing c f.val g.val)

/-- Bifunctor on the full category of sums and projection images. -/
def tensorBifunctor : (CBU.{w} bordisms partitionFunction traceFolds × CBU.{w} bordisms partitionFunction
    traceFolds) ⥤ CBU.{w} bordisms partitionFunction traceFolds where
  obj a := tensor partialComposition cylinders gluing a.1 a.2
  map m := tensorMap partialComposition cylinders gluing m.1 m.2
  map_id a := tensorMap_id partialComposition cylinders gluing a.1 a.2
  map_comp m n := tensorMap_comp partialComposition cylinders gluing m.1 m.2 n.1 n.2

theorem tensorMap_entry (f : X ⟶ X') (g : Y ⟶ Y') (i : X.ambient.Index) (j : Y.ambient.Index)
    (k : X'.ambient.Index) (l : Y'.ambient.Index) :
    (BUSum.entry (tensorMap partialComposition cylinders gluing f g).val (i,j) (k,l)).val =
      partialComposition.product partitionFunction (BUSum.entry f.val i k).val (BUSum.entry g.val j l).val :=
  BUSum.tensorMap_entry partialComposition cylinders gluing f.val g.val i j k l

theorem tensorMap_unique (f : X ⟶ X') (g : Y ⟶ Y')
    (T : tensor partialComposition cylinders gluing X Y ⟶ tensor partialComposition cylinders gluing X' Y')
    (h : ∀ i j k l, (BUSum.entry T.val (i,j) (k,l)).val =
      partialComposition.product partitionFunction (BUSum.entry f.val i k).val (BUSum.entry g.val j l).val) :
    T = tensorMap partialComposition cylinders gluing f g :=
  hom_ext (BUSum.tensorMap_unique partialComposition cylinders gluing f.val g.val T.val h)

end Wormholes.TracePairingData.CBU
