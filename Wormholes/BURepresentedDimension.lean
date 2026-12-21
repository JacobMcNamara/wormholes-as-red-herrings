module

public import Wormholes.BUCategoricalDimension
public import Wormholes.BUSectorTrace
public import Wormholes.BUImageTensor
public import Wormholes.BUTraceSum
public import Wormholes.SectorInclusions

/-!
# Dimension of projections with Hilbert representatives

The finite atomic resolution of a represented geometric projection is
still a resolution after passing to the completed category. Its categorical
dimension is therefore the squared Hilbert norm of its representing ket.
For disjoint unions the tensor comparison and the tensor norm formula
then give multiplicativity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup) {A B : ProjectorImage bordisms partitionFunction traceFolds}

theorem dimension_sector (h : A.IsMinimal) :
    dimension cylinders (ofProjector.{w} A) = ENNReal.ofReal (A.dimension cylinders h) := by
  obtain ⟨d⟩ := atomic cylinders (ofProjector.{w} A)
  exact (dimension_eq_weightedNormSq_id cylinders d).trans (d.weightedNormSq_id_sector cylinders h)

theorem dimension_unit (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :
    dimension cylinders (tensorUnit.{w} spatial partitionFunction traceFolds) = 1 := by
  obtain ⟨d⟩ := atomic cylinders (tensorUnit.{w} spatial partitionFunction traceFolds)
  exact (dimension_eq_weightedNormSq_id cylinders d).trans (d.weightedNormSq_id_unit cylinders spatial
    partitionFunction traceFolds)

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}

private theorem resolution_isometry (resolution : sectors.Resolution A) (i : resolution.pieces) :
    imageMap.{w} (resolution.incl i) ≫ dagger (imageMap (resolution.incl i)) =
      𝟙 (ofProjector (sectors.rep (resolution.label i))) := by
  rw [← imageMap_dagger, ← resolution.retr_eq_dagger, ← imageMap_comp, resolution.incl_retr,
    imageMap_id]

private theorem weak_sum_resolution (resolution : sectors.Resolution A) :
    HasSum (fun i : resolution.pieces =>
      weak (dagger (imageMap.{w} (resolution.incl i)) ≫ imageMap (resolution.incl i)))
      (weak (𝟙 (ofProjector.{w} A))) := by
  have hp : ∑ i : resolution.pieces, imageMap.{w} (resolution.retr i ≫ resolution.incl i) =
      𝟙 (ofProjector.{w} A) := by
    change ∑ i : resolution.pieces, imageHomEquiv.{w} A A (resolution.retr i ≫ resolution.incl i) = _
    rw [← map_sum, resolution.total_id]
    rfl
  have he : weak (𝟙 (ofProjector.{w} A)) =
      ∑ i : resolution.pieces, weak (imageMap.{w} (resolution.retr i ≫ resolution.incl i)) := by
    rw [← hp]
    exact map_sum (weakLinear _ _) (fun i : resolution.pieces =>
      imageMap.{w} (resolution.retr i ≫ resolution.incl i)) Finset.univ
  simp only [imageMap_comp, resolution.retr_eq_dagger, imageMap_dagger] at he
  rw [he]
  exact hasSum_fintype _

/-- The categorical dimension of a represented projection agrees with
the squared Hilbert norm of its representative. -/
theorem dimension_of_hsProjector (a : A.HSProjector) :
    dimension cylinders (ofProjector.{w} A) = ENNReal.ofReal (‖a.ket‖ ^ 2) := by
  let V := sectorRepresentatives partitionFunction traceFolds cylinders
  obtain ⟨T⟩ := V.exists_resolution A a.ket a.eq
  refine (dimension_of_decomposition cylinders
    (Y := fun i : T.pieces => ofProjector.{w} (V.rep (T.label i)))
    (fun i => imageMap (T.incl i)) (resolution_isometry T) (weak_sum_resolution T)).trans ?_
  rw [tsum_fintype, ← T.sum_sectorDimensions cylinders a.ket a.eq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => zero_le_one.trans (V.sectorDimension_ge_one cylinders (T.label i)))]
  exact Finset.sum_congr rfl fun i _ => dimension_sector cylinders (V.minimal (T.label i))

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)

/-- The tensor of represented projections has multiplicative dimension. -/
theorem dimension_tensor_hsProjector (a : A.HSProjector) (b : B.HSProjector) :
    dimension cylinders (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (ofProjector.{w} A) (ofProjector B)) =
      dimension cylinders (ofProjector.{w} A) * dimension cylinders (ofProjector.{w} B) := by
  let e := imageTensor.{w} symmetricLaws A B
  have he : e.inv = dagger e.hom := imageTensor_unitary symmetricLaws A B
  refine (dimension_unitary cylinders e.hom (by rw [← he, e.hom_inv_id])
    (by rw [← he, e.inv_hom_id])).trans ?_
  have hn : ‖(symmetricLaws.prodHSProjector a b).ket‖ ^ 2 = ‖a.ket‖ ^ 2 * ‖b.ket‖ ^ 2 :=
    TensorData.PartialComposition.tensor_representative_norm_sq (disjointUnion :=
      disjointUnion) partitionFunction a.ket b.ket
  rw [dimension_of_hsProjector cylinders (symmetricLaws.prodHSProjector a b),
    dimension_of_hsProjector cylinders a,
    dimension_of_hsProjector cylinders b, hn, ENNReal.ofReal_mul (sq_nonneg _)]

end Wormholes.TracePairingData.CBU
