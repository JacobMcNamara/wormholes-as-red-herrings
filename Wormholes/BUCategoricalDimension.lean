module

public import Wormholes.BUPositiveTrace
public import Wormholes.SectorDimension

/-!
# Categorical dimension d_X = tr(id_X) (7.62)

Compute the trace by decomposing X into μ-sectors. Each copy of
μ contributes d_μ ≥ 1. Thus d_X is finite exactly when there are
finitely many summands. Integrality for finite-dimensional objects
follows from integrality on each μ-sector.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)
    (d : SectorResolution X)

/-- d_X = tr(id_X) ∈ [0,∞] in (7.62). -/
def dimension (X : CBU.{w} bordisms partitionFunction traceFolds) : ℝ≥0∞ := positiveTrace cylinders (𝟙 X)

/-- Finite-dimensionality as defined by the positive trace. -/
def IsFiniteDimensional (X : CBU.{w} bordisms partitionFunction traceFolds) : Prop := dimension cylinders X ≠ ∞

theorem dimension_eq_weightedNormSq_id : dimension cylinders X = d.weightedNormSq cylinders (𝟙 X) := by
  simpa only [dagger_id, Category.id_comp, dimension] using positiveTrace_square cylinders d (𝟙 X)

theorem dimension_eq_tsum : dimension cylinders X = ∑' i : d.occurrences, d.sectorDimension cylinders i := by
  rw [dimension_eq_weightedNormSq_id cylinders d, SectorResolution.weightedNormSq]
  exact tsum_congr fun i => by rw [Category.comp_id, i.val.enorm_ι cylinders, one_pow, mul_one]

theorem dimension_unitary (v : X ⟶ Y) (hv : v ≫ dagger v = 𝟙 X)
    (hw : dagger v ≫ v = 𝟙 Y) : dimension cylinders X = dimension cylinders Y := by
  rw [dimension, dimension, ← hv, ← hw, positiveTrace_cyclic]

theorem dimension_eq_zero_iff : dimension cylinders X = 0 ↔ (𝟙 X : X ⟶ X) = 0 := by
  simpa only [dagger_id, Category.id_comp, dimension] using
    positiveTrace_square_eq_zero_iff cylinders (𝟙 X)

theorem one_le_dimension (hx : (𝟙 X : X ⟶ X) ≠ 0) : 1 ≤ dimension cylinders X := by
  obtain ⟨e⟩ := atomic cylinders X
  have hn : Nonempty e.occurrences := by
    by_contra! h
    apply hx
    exact e.hom_ext fun i => isEmptyElim i
  obtain ⟨i⟩ := hn
  rw [dimension_eq_tsum cylinders e]
  exact (e.one_le_sectorDimension cylinders i).trans (le_tsum (f := e.sectorDimension cylinders) i)

theorem finiteDimensional_iff : IsFiniteDimensional cylinders X ↔ Finite d.occurrences := by
  rw [IsFiniteDimensional, dimension_eq_tsum cylinders d]
  constructor
  · intro h
    have hf := ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
    exact Set.finite_univ_iff.mp (hf.subset fun i _ => d.one_le_sectorDimension cylinders i)
  · intro h
    let _ := Fintype.ofFinite d.occurrences
    rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (d.sectorDimension_ne_top cylinders i)).ne

theorem dimension_eq_sum [Fintype d.occurrences] :
    dimension cylinders X = ∑ i : d.occurrences, d.sectorDimension cylinders i := by
  rw [dimension_eq_tsum cylinders d, tsum_fintype]

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)

include symmetricLaws in
theorem dimension_integral (hx : IsFiniteDimensional cylinders X) :
    ∃ n : ℕ, dimension cylinders X = n := by
  obtain ⟨e⟩ := atomic cylinders X
  let _ := (finiteDimensional_iff cylinders e).mp hx
  let _ := Fintype.ofFinite e.occurrences
  choose n _ hn using fun i : e.occurrences => symmetricLaws.dimension i.val.obj i.val.minimal
  refine ⟨∑ i, n i, ?_⟩
  rw [dimension_eq_sum cylinders e, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [SectorResolution.sectorDimension, hn i, ENNReal.ofReal_natCast]

end Wormholes.TracePairingData.CBU
