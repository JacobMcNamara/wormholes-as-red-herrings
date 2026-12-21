module

public import Wormholes.BUImageDuality
public import Wormholes.BUSimpleTensorUnit
public import Wormholes.BUOrder
public import Wormholes.BoundaryGeometry

/-!
# Rigid generation

The simple tensor unit and the generators are part of the construction.
Every simple object has its actual conjugate as both a left and a right
dual, and the summands can be taken to be one-boundary projection images.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}


theorem IsSector.bar_pairings (h : IsSector X) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (ExactPairing X (barObject symmetricLaws boundaryGeometry.unitorLaws X)) ∧
    Nonempty (ExactPairing (barObject symmetricLaws boundaryGeometry.unitorLaws X) X) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  obtain ⟨A, ha, v, hv, hw⟩ := h.exists_unitary_from_minimalProjector cylinders
  let e : X ≅ ofProjector A := ⟨dagger v, v, hw, hv⟩
  let b : barObject symmetricLaws boundaryGeometry.unitorLaws X ≅ barObject symmetricLaws
    boundaryGeometry.unitorLaws (ofProjector A) :=
    (barFunctor symmetricLaws boundaryGeometry.unitorLaws).mapIso e
  let := imageBarPair.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws (A.hsProjector cylinders ha)
  let := barProjectionPair.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws (A.hsProjector cylinders ha)
  exact ⟨⟨exactPairingCongr e b⟩, ⟨exactPairingCongr b e⟩⟩

/-- The sector inclusions in the resolution have orthogonal ranges with
strong and weak-star sum the identity. No size restriction is needed. -/
theorem rigid_generation (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    IsSector (tensorUnit.{w} spatial partitionFunction traceFolds) ∧
    ∃ d : SectorResolution X, ∀ i : d.occurrences,
      let μ := ofProjector.{w} i.val.obj
      IsSector μ ∧ Nonempty (ExactPairing μ (barObject symmetricLaws boundaryGeometry.unitorLaws μ)) ∧
        Nonempty (ExactPairing (barObject symmetricLaws boundaryGeometry.unitorLaws μ) μ) := by
  obtain ⟨d⟩ := atomic cylinders X
  refine ⟨tensorUnit_simple cylinders spatial partitionFunction traceFolds, d, fun i => ?_⟩
  exact ⟨d.sector cylinders i,
    ⟨imageBarPair symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
      (i.val.obj.hsProjector cylinders i.val.minimal)⟩,
    ⟨barProjectionPair symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws (i.val.obj.hsProjector cylinders i.val.minimal)⟩⟩

end Wormholes.TracePairingData.CBU

namespace Wormholes.TracePairingData.CBU

universe t v₀ u₀ q₀ r₀
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,q₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,q₀,r₀} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

/-- With the sum indexed in the object universe this is a unitary
decomposition of the object itself, including the empty sum. -/
theorem rigid_sum (X : CBU.{max v₀ r₀ t} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{max v₀ r₀ t} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    ∃ (I : Type (max v₀ r₀ t)) (V : I → CBU.{max v₀ r₀ t} bordisms partitionFunction traceFolds),
      (∀ i, IsSector (V i) ∧ Nonempty (ExactPairing (V i) (barObject symmetricLaws boundaryGeometry.unitorLaws
        (V i))) ∧
        Nonempty (ExactPairing (barObject symmetricLaws boundaryGeometry.unitorLaws (V i)) (V i))) ∧
        ∃ e : sum V ≅ X, e.inv = dagger e.hom := by
  obtain ⟨_,d,h⟩ := rigid_generation symmetricLaws boundaryGeometry X
  obtain ⟨e,he,_⟩ := SectorResolution.sum_unitary.{t} d
  exact ⟨d.occurrences, fun i => ofProjector i.val.obj, h, e, he⟩

end Wormholes.TracePairingData.CBU
