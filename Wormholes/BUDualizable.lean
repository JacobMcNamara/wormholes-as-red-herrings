module

public import Wormholes.BUSectorTrace
public import Wormholes.BUCategoricalDimension
public import Wormholes.BURigidGeneration
public import Wormholes.BUExactFinite
public import Wormholes.BUFinitePairing

/-!
# Dualizability and finite categorical dimension

The equivalence holds for every projection on a possibly infinite
Hilbert sum. The forward implication tests an arbitrary dual against
the range projections of a sector resolution. The reverse implication
produces pairings with the geometric conjugate.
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


/-- Both exact pairings use the conjugate of the original object. -/
theorem IsFiniteDimensional.bar_pairings (hx : IsFiniteDimensional cylinders X) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (ExactPairing X (barObject symmetricLaws boundaryGeometry.unitorLaws X)) ∧
      Nonempty (ExactPairing (barObject symmetricLaws boundaryGeometry.unitorLaws X) X) := by
  obtain ⟨d⟩ := atomic cylinders X
  let _ := (finiteDimensional_iff cylinders d).mp hx
  let _ := Fintype.ofFinite d.occurrences
  exact ⟨⟨d.rightPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws⟩,
    ⟨d.leftPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws⟩⟩

theorem hasRightDual_iff (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (HasRightDual X) ↔ IsFiniteDimensional cylinders X := by
  let _ : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  constructor
  · rintro ⟨q⟩
    obtain ⟨d⟩ := atomic cylinders X
    exact (finiteDimensional_iff cylinders d).mpr (finite_of_exact_right symmetricLaws boundaryGeometry.carrier
      boundaryGeometry.unitorLaws q.exact d)
  · intro h
    obtain ⟨q⟩ := (h.bar_pairings symmetricLaws boundaryGeometry).1
    exact ⟨{ rightDual := barObject symmetricLaws boundaryGeometry.unitorLaws X, exact := q }⟩

theorem hasLeftDual_iff (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (HasLeftDual X) ↔ IsFiniteDimensional cylinders X := by
  let _ : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  constructor
  · rintro ⟨q⟩
    obtain ⟨d⟩ := atomic cylinders X
    exact (finiteDimensional_iff cylinders d).mpr (finite_of_exact_left symmetricLaws boundaryGeometry.carrier
      boundaryGeometry.unitorLaws q.exact d)
  · intro h
    obtain ⟨q⟩ := (h.bar_pairings symmetricLaws boundaryGeometry).2
    exact ⟨{ leftDual := barObject symmetricLaws boundaryGeometry.unitorLaws X, exact := q }⟩

/-- The two-sided version with both duals specified. -/
theorem dualizable_iff (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (Nonempty (ExactPairing X (barObject symmetricLaws boundaryGeometry.unitorLaws X)) ∧
      Nonempty (ExactPairing (barObject symmetricLaws boundaryGeometry.unitorLaws X) X)) ↔
      IsFiniteDimensional cylinders X := by
  refine ⟨?_, fun h => h.bar_pairings symmetricLaws boundaryGeometry⟩
  rintro ⟨⟨p⟩, _⟩
  obtain ⟨d⟩ := atomic cylinders X
  exact (finiteDimensional_iff cylinders d).mpr (finite_of_exact_right symmetricLaws boundaryGeometry.carrier
    boundaryGeometry.unitorLaws p d)

theorem IsFiniteDimensional.bar (hx : IsFiniteDimensional cylinders X) :
    IsFiniteDimensional cylinders (barObject symmetricLaws boundaryGeometry.unitorLaws X) := by
  obtain ⟨d⟩ := atomic cylinders (barObject symmetricLaws boundaryGeometry.unitorLaws X)
  obtain ⟨p⟩ := (hx.bar_pairings symmetricLaws boundaryGeometry).1
  exact (finiteDimensional_iff cylinders d).mpr (finite_of_exact_left symmetricLaws boundaryGeometry.carrier
    boundaryGeometry.unitorLaws p d)

theorem IsSector.finiteDimensional (cylinders : bordisms.CylinderSemigroup) (h : IsSector X) :
    IsFiniteDimensional cylinders X := by
  obtain ⟨A,ha,v,hv,hw⟩ := h.exists_unitary_from_minimalProjector cylinders
  rw [IsFiniteDimensional, ← dimension_unitary cylinders v hv hw]
  obtain ⟨d⟩ := atomic cylinders (ofProjector.{w} A)
  rw [dimension_eq_weightedNormSq_id cylinders d, d.weightedNormSq_id_sector cylinders ha]
  exact ENNReal.ofReal_ne_top

include boundaryGeometry in
theorem IsFiniteDimensional.tensor (hx : IsFiniteDimensional cylinders X)
    (hy : IsFiniteDimensional cylinders Y) :
    IsFiniteDimensional cylinders (CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue X Y) := by
  let _ : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  obtain ⟨p⟩ := (hasRightDual_iff symmetricLaws boundaryGeometry X).mpr hx
  obtain ⟨q⟩ := (hasRightDual_iff symmetricLaws boundaryGeometry Y).mpr hy
  exact (hasRightDual_iff symmetricLaws boundaryGeometry _).mp ⟨rightDualTensor p q⟩

end Wormholes.TracePairingData.CBU
