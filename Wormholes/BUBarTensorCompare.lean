module

public import Wormholes.BUBarTensorCorner
public import Wormholes.BUReindexTensor
public import Wormholes.BUTensorCornerIso

/-!
# Comparing the two orders of conjugation

Suppose a geometric comparison is specified in one order. On all
projection images, the comparison obtained by exchanging its two
inputs is the composite with the actual symmetry of disjoint union.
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
  (unitorLaws : boundaryOps.UnitorLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

section Reversed

variable (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A))
  (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

theorem barSumTensor_from_reversed (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensorSwap symmetricLaws (barSum kets X) (barSum kets Y) ≫ barSumTensorRev symmetricLaws ν X Y =
      barSumTensor symmetricLaws (fun A B => boundaryOps.comp (ν A B) (boundaryOps.swap (kets.bar A)
        (kets.bar B))) X Y := by
  unfold BUSum.tensorSwap barSumTensorRev barSumTensor
  erw [BUSum.reindex_comp]
  rfl

theorem barTensorIso_from_reversed (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorSwap symmetricLaws (barObject symmetricLaws unitorLaws X) (barObject symmetricLaws unitorLaws
      Y)).hom ≫
        (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).hom =
      (barTensorIso symmetricLaws unitorLaws (fun A B => boundaryOps.comp (ν A B)
        (boundaryOps.swap (kets.bar A) (kets.bar B)))
        (fun f g => barTensor_ordered_of_reversed symmetricLaws boundaryGeometry ν hν f g) X Y).hom :=
  ((ambient_tensorSwap symmetricLaws (barObject symmetricLaws unitorLaws X)
    (barObject symmetricLaws unitorLaws Y)).comp
    (ambient_barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y)).eq
    (ambient_barTensorIso symmetricLaws unitorLaws _ (fun f g => barTensor_ordered_of_reversed symmetricLaws
      boundaryGeometry ν hν f g) X Y)
    (barSumTensor_from_reversed symmetricLaws ν X.ambient Y.ambient)

end Reversed

section Ordered

variable (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
  (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

include boundaryGeometry hμ in
theorem barTensor_reversed_of_ordered {A B C V : Obj} (f : bordisms.Hom A B) (g : bordisms.Hom C V) :
    boundaryOps.post (boundaryOps.comp (μ B V) (boundaryOps.swap (kets.bar V) (kets.bar B)))
      (boundaryOps.pre (boundaryOps.comp (μ A C) (boundaryOps.swap (kets.bar C) (kets.bar A)))
        (disjointUnion.pair (symmetricLaws.glue.conj g) (symmetricLaws.glue.conj f))) =
          symmetricLaws.glue.conj (disjointUnion.pair f g) := by
  rw [boundaryGeometry.action.simultaneous_comp, boundaryGeometry.swap, hμ]

theorem barSumTensor_from_ordered (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    BUSum.tensorSwap symmetricLaws (barSum kets Y) (barSum kets X) ≫ barSumTensor symmetricLaws μ X Y =
      barSumTensorRev symmetricLaws (fun A B => boundaryOps.comp (μ A B) (boundaryOps.swap (kets.bar B)
        (kets.bar A))) X Y := by
  unfold BUSum.tensorSwap barSumTensorRev barSumTensor
  erw [BUSum.reindex_comp]
  rfl

theorem barTensorIso_from_ordered (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorSwap symmetricLaws (barObject symmetricLaws unitorLaws Y) (barObject symmetricLaws unitorLaws
      X)).hom ≫
        (barTensorIso symmetricLaws unitorLaws μ hμ X Y).hom =
      (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry (fun A B => boundaryOps.comp (μ A B)
        (boundaryOps.swap (kets.bar B) (kets.bar A)))
        (fun f g => barTensor_reversed_of_ordered symmetricLaws boundaryGeometry μ hμ f g) X Y).hom :=
  ((ambient_tensorSwap symmetricLaws (barObject symmetricLaws unitorLaws Y)
    (barObject symmetricLaws unitorLaws X)).comp
    (ambient_barTensorIso symmetricLaws unitorLaws μ hμ X Y)).eq
    (ambient_barTensorRevIso symmetricLaws unitorLaws boundaryGeometry _ (fun f g =>
      barTensor_reversed_of_ordered symmetricLaws boundaryGeometry μ hμ f g) X Y)
    (barSumTensor_from_ordered symmetricLaws μ X.ambient Y.ambient)

end Ordered

end Wormholes.TracePairingData.CBU
