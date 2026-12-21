module

public import Wormholes.BUBarFunctor
public import Wormholes.BUConjugateContinuity

/-!
# Conjugation in the weak-star topology

Both directions are weak-star continuous on full hom spaces. For the
inverse the test vectors are transported by the inverse overlap maps.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Classical Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

theorem barMap_apply (f : X ⟶ Y) (A : Obj) (x : X.ambient.overlapSpace (kets.bar A)) :
    (barMap symmetricLaws unitorLaws f).val.val A (sumAuxiliary symmetricLaws unitorLaws X.ambient A x) =
      sumAuxiliary symmetricLaws unitorLaws Y.ambient A (f.val.val (kets.bar A) x) := by
  exact antiTransport_map (sumAuxiliary symmetricLaws unitorLaws X.ambient A)
    (sumAuxiliary symmetricLaws unitorLaws Y.ambient A)
    (f.val.val (kets.bar A)) x

theorem barMap_overlap (f : X ⟶ Y) (A : Obj) (x : X.ambient.overlapSpace A) :
    (barMap symmetricLaws unitorLaws f).val.val (kets.bar A) (sumOverlap symmetricLaws unitorLaws X.ambient
      A x) =
      sumOverlap symmetricLaws unitorLaws Y.ambient A (f.val.val A x) := by
  change (barSumMap symmetricLaws unitorLaws f.val).val (kets.bar A) _ = _
  rw [barSumMap_bar]
  exact antiTransport_map (sumOverlap symmetricLaws unitorLaws X.ambient A)
    (sumOverlap symmetricLaws unitorLaws Y.ambient A)
    (f.val.val A) x

theorem unbarMap_apply (f : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws Y)
    (A : Obj)
    (x : (barSum kets X.ambient).overlapSpace (kets.bar A)) :
    (unbarMap symmetricLaws unitorLaws f).val.val A ((sumOverlap symmetricLaws unitorLaws X.ambient A).symm x) =
      (sumOverlap symmetricLaws unitorLaws Y.ambient A).symm (f.val.val (kets.bar A) x) := by
  exact antiTransport_map (sumOverlap symmetricLaws unitorLaws X.ambient A).symm
    (sumOverlap symmetricLaws unitorLaws Y.ambient A).symm (f.val.val (kets.bar A)) x

theorem barMap_normal :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (barMap symmetricLaws unitorLaws (fromWeak φ))) :=
  continuous_weak_conjugate (barMap symmetricLaws unitorLaws) kets.bar (sumAuxiliary symmetricLaws unitorLaws
    X.ambient)
    (sumAuxiliary symmetricLaws unitorLaws Y.ambient) (barMap_apply symmetricLaws unitorLaws)

theorem unbarMap_normal :
    Continuous (fun φ : WeakDual ℂ (Predual (barObject symmetricLaws unitorLaws X)
      (barObject symmetricLaws unitorLaws Y)) =>
      weak (unbarMap symmetricLaws unitorLaws (fromWeak φ))) :=
  continuous_weak_conjugate (unbarMap symmetricLaws unitorLaws) kets.bar
    (fun A => (sumOverlap symmetricLaws unitorLaws X.ambient A).symm)
    (fun A => (sumOverlap symmetricLaws unitorLaws Y.ambient A).symm) (unbarMap_apply symmetricLaws unitorLaws)

variable {α : Type*} {ℓ : Filter α}

theorem tendsto_barMap {g : α → (X ⟶ Y)} {f : X ⟶ Y}
    (hg : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f))) :
    Tendsto (fun a => weak (barMap symmetricLaws unitorLaws (g a))) ℓ (𝓝 (weak (barMap symmetricLaws unitorLaws
      f))) :=
  tendsto_weak_conjugate (barMap symmetricLaws unitorLaws) kets.bar (sumAuxiliary symmetricLaws unitorLaws
    X.ambient)
    (sumAuxiliary symmetricLaws unitorLaws Y.ambient) (barMap_apply symmetricLaws unitorLaws) hg

/-- Conjugation detects and preserves convergence without a bound on the net. -/
theorem tendsto_barMap_iff (g : α → (X ⟶ Y)) (f : X ⟶ Y) :
    Tendsto (fun a => weak (barMap symmetricLaws unitorLaws (g a))) ℓ (𝓝 (weak (barMap symmetricLaws unitorLaws
      f))) ↔
      Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) := by
  refine ⟨fun hg => ?_, tendsto_barMap symmetricLaws unitorLaws⟩
  simpa only [unbarMap_barMap] using tendsto_weak_conjugate (unbarMap symmetricLaws unitorLaws) kets.bar
    (fun A => (sumOverlap symmetricLaws unitorLaws X.ambient A).symm)
    (fun A => (sumOverlap symmetricLaws unitorLaws Y.ambient A).symm)
      (unbarMap_apply symmetricLaws unitorLaws) hg

end Wormholes.TracePairingData.CBU
