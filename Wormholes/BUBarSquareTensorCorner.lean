module

public import Wormholes.BUBarEquivalence
public import Wormholes.BUBarTensorCompare

/-!
# Tensor compatibility of the double identification on projection images

The equation on every projection image is equivalent to the equation
on the ambient sums. The converse tests it on the identity projections.
This reduction uses the specified geometric double throughout.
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
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem ambient_geometricBarComponent (X : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (geometricBarComponent symmetricLaws unitorLaws X) (barSumUnitary symmetricLaws X.ambient) :=
  ⟨rfl, barSumUnitary_natural symmetricLaws unitorLaws (auxiliaryConjugation_overlap symmetricLaws unitorLaws
    partitionFunction traceFolds) X.projector⟩

/-- The composite around the tensor comparison diagram for the square. -/
def tensorDoublePath (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    X ⊠ Y ⟶ barObject symmetricLaws unitorLaws (barObject symmetricLaws unitorLaws (X ⊠ Y)) :=
  (geometricBarComponent symmetricLaws unitorLaws X ⊠ₘ geometricBarComponent symmetricLaws unitorLaws Y) ≫
    (barTensorIso symmetricLaws unitorLaws μ hμ (barObject symmetricLaws unitorLaws X)
      (barObject symmetricLaws unitorLaws Y)).hom ≫
      barMap symmetricLaws unitorLaws (barTensorIso symmetricLaws unitorLaws μ hμ X Y).hom

def tensorDoubleSumPath (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensor disjointUnion X Y ⟶ barSum kets (barSum kets (BUSum.tensor disjointUnion X Y)) :=
  BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
    (barSumUnitary symmetricLaws X) (barSumUnitary symmetricLaws Y) ≫
    barSumTensor symmetricLaws μ (barSum kets X) (barSum kets Y) ≫ barSumMap symmetricLaws unitorLaws
      (barSumTensor symmetricLaws μ X Y)

theorem ambient_tensorDoublePath (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y)
      (tensorDoubleSumPath symmetricLaws unitorLaws partitionFunction traceFolds μ X.ambient Y.ambient) := by
  have t := (ambient_geometricBarComponent symmetricLaws unitorLaws partitionFunction traceFolds X).tensor
    (ambient_geometricBarComponent symmetricLaws unitorLaws partitionFunction traceFolds Y)
      symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  exact t.comp ((ambient_barTensorIso symmetricLaws unitorLaws μ hμ (barObject symmetricLaws unitorLaws X)
    (barObject symmetricLaws unitorLaws Y)).comp
    ((ambient_barTensorIso symmetricLaws unitorLaws μ hμ X Y).bar symmetricLaws unitorLaws))

variable {partitionFunction traceFolds} in
theorem AmbientMap.full_source {X Y : CBU.{w} bordisms partitionFunction traceFolds} {f : X ⟶ Y}
    {v : X.ambient ⟶ Y.ambient} (h : AmbientMap f v) (hp : X.projector = 𝟙 X.ambient) :
    f.val = v := by rw [h.src, hp, Category.id_comp]

/-- Checking uncut sums exactly tests the square on the entire completion. -/
theorem tensorDoublePath_iff_sums :
    (∀ X Y : CBU.{w} bordisms partitionFunction traceFolds,
      tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y =
        geometricBarComponent symmetricLaws unitorLaws (X ⊠ Y)) ↔
    (∀ X Y : BUSum.{w} bordisms partitionFunction traceFolds,
      tensorDoubleSumPath symmetricLaws unitorLaws partitionFunction traceFolds μ X Y =
        barSumUnitary symmetricLaws (BUSum.tensor disjointUnion X Y)) := by
  constructor
  · intro h X Y
    have p : (ofSum X ⊠ ofSum Y).projector = 𝟙 (ofSum X ⊠ ofSum Y).ambient :=
      BUSum.tensorMap_id symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue X Y
    have a := (ambient_tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ (ofSum X)
      (ofSum Y)).full_source p
    rw [h] at a
    exact a.symm.trans ((ambient_geometricBarComponent symmetricLaws unitorLaws partitionFunction traceFolds
      (ofSum X ⊠ ofSum Y)).full_source p)
  · intro h X Y
    exact (ambient_tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y).eq
      (ambient_geometricBarComponent symmetricLaws unitorLaws partitionFunction traceFolds (X ⊠ Y))
        (h X.ambient Y.ambient)

end Wormholes.TracePairingData.CBU
