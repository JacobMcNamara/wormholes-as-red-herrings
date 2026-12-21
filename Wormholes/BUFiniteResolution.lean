module

public import Wormholes.BUAtomic
public import Wormholes.BUWeakSum
public import Wormholes.BUBarFunctor

/-!
# Finite resolutions and their conjugates

A finite resolution gives an equality of endomorphisms via the injective
weak-star coordinate map. Geometric conjugation preserves this equation,
including the multiplicities of the orthogonal summands.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- The finite sum of the range projections equals the identity of the image. -/
theorem sum_id (d : SectorResolution X) [Fintype d.occurrences] :
    (∑ i : d.occurrences, dagger i.val.inclusion ≫ i.val.inclusion) = 𝟙 X := by
  have h : weak (∑ i : d.occurrences, i.val.range) = weak (𝟙 X) :=
    (map_sum (weakLinear X X) (fun i : d.occurrences => i.val.range) Finset.univ).trans
      ((hasSum_fintype (fun i : d.occurrences => weak i.val.range)).unique d.normal)
  simpa only [fromWeak_weak, SectorIn.range] using congrArg fromWeak h

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (d : SectorResolution X)

theorem bar_isometry (i : d.occurrences) :
    barMap symmetricLaws unitorLaws i.val.inclusion ≫ dagger (barMap symmetricLaws unitorLaws i.val.inclusion) =
      𝟙 (barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj)) := by
  rw [← barMap_dagger, ← barMap_comp, i.val.isometry, barMap_id]

theorem bar_orthogonal {i j : d.occurrences} (h : i ≠ j) :
    barMap symmetricLaws unitorLaws i.val.inclusion ≫ dagger (barMap symmetricLaws unitorLaws
      j.val.inclusion) = 0 := by
  have ho : i.val.inclusion ≫ dagger j.val.inclusion = 0 :=
    d.orthogonal i.property j.property (fun e => h (Subtype.ext e))
  rw [← barMap_dagger, ← barMap_comp, ho]
  exact map_zero (barHomEquiv symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (ofProjector.{w} j.val.obj))

/-- The conjugate inclusions resolve the identity of the conjugate image. -/
theorem sum_bar_id [Fintype d.occurrences] :
    (∑ i : d.occurrences, dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ≫
      barMap symmetricLaws unitorLaws i.val.inclusion) =
      𝟙 (barObject symmetricLaws unitorLaws X) := by
  have h : barMap symmetricLaws unitorLaws (∑ i : d.occurrences, dagger i.val.inclusion ≫ i.val.inclusion) =
      ∑ i : d.occurrences, barMap symmetricLaws unitorLaws (dagger i.val.inclusion ≫ i.val.inclusion) :=
    map_sum (barHomEquiv symmetricLaws unitorLaws X X) (fun i : d.occurrences => dagger i.val.inclusion ≫
      i.val.inclusion)
      Finset.univ
  rw [sum_id, barMap_id] at h
  simp only [barMap_comp, barMap_dagger] at h
  exact h.symm

end Wormholes.TracePairingData.CBU.SectorResolution
