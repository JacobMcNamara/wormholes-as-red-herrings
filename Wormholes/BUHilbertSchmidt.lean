module

public import Wormholes.BUDualizable
public import Wormholes.BUTraceTensor

/-!
# Hilbert–Schmidt arrows and duals

Use the positive trace on the category to measure an arrow. Its
squared Hilbert–Schmidt norm is the weighted sum of squared matrix
entries in any two sector resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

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


/-- Extended squared norm, finite precisely on Hilbert–Schmidt arrows. -/
def hsNormSq (cylinders : bordisms.CylinderSemigroup) (f : X ⟶ Y) : ℝ≥0∞ :=
  positiveTrace cylinders (f ≫ dagger f)

def IsHilbertSchmidt (cylinders : bordisms.CylinderSemigroup) (f : X ⟶ Y) : Prop :=
  hsNormSq cylinders f ≠ ∞

theorem hsNormSq_matrix (cylinders : bordisms.CylinderSemigroup) (d : SectorResolution X)
    (e : SectorResolution Y) (f : X ⟶ Y) :
    hsNormSq cylinders f = ∑' i : d.occurrences, ∑' j : e.occurrences,
      d.sectorDimension cylinders i * ‖(i.val.inclusion ≫ f) ≫ dagger j.val.inclusion‖ₑ ^ 2 :=
  (positiveTrace_square cylinders d f).trans (d.weightedNormSq_matrix cylinders e f)

theorem hsNormSq_dagger (cylinders : bordisms.CylinderSemigroup) (f : X ⟶ Y) :
    hsNormSq cylinders (dagger f) = hsNormSq cylinders f := by
  rw [hsNormSq, dagger_dagger, hsNormSq, positiveTrace_cyclic]

theorem hsNormSq_eq_zero_iff (cylinders : bordisms.CylinderSemigroup) (f : X ⟶ Y) :
    hsNormSq cylinders f = 0 ↔ f = 0 := positiveTrace_square_eq_zero_iff cylinders f

theorem hsNormSq_id (cylinders : bordisms.CylinderSemigroup) (X : CBU.{w} bordisms partitionFunction
    traceFolds) :
    hsNormSq cylinders (𝟙 X) = dimension cylinders X := by
  rw [hsNormSq, dagger_id, Category.id_comp, dimension]

theorem hsNormSq_comp_le (cylinders : bordisms.CylinderSemigroup) (f : X ⟶ Y) (g : Y ⟶ W) :
    hsNormSq cylinders (f ≫ g) ≤ ‖g‖ₑ ^ 2 * hsNormSq cylinders f := by
  obtain ⟨d⟩ := atomic cylinders X
  rw [hsNormSq, hsNormSq, positiveTrace_square cylinders d, positiveTrace_square cylinders d,
    SectorResolution.weightedNormSq, SectorResolution.weightedNormSq, ← ENNReal.tsum_mul_left]
  refine CompleteLattice.summable.tsum_le_tsum (fun i => ?_) CompleteLattice.summable
  rw [mul_left_comm (‖g‖ₑ ^ 2), ← mul_pow, ← Category.assoc]
  refine mul_le_mul_right (pow_le_pow_left₀ (by exact zero_le) ?_ _) _
  simpa only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (comp_norm_le (i.val.inclusion ≫ f) g)

theorem IsHilbertSchmidt.dagger_map {f : X ⟶ Y} (hf : IsHilbertSchmidt cylinders f) :
    IsHilbertSchmidt cylinders (dagger f) := by
  rwa [IsHilbertSchmidt, hsNormSq_dagger]

theorem IsHilbertSchmidt.post {f : X ⟶ Y} (hf : IsHilbertSchmidt cylinders f) (g : Y ⟶ W) :
    IsHilbertSchmidt cylinders (f ≫ g) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hf)
    (hsNormSq_comp_le cylinders f g)

theorem IsHilbertSchmidt.pre {g : Y ⟶ W} (hg : IsHilbertSchmidt cylinders g) (f : X ⟶ Y) :
    IsHilbertSchmidt cylinders (f ≫ g) := by
  simpa only [dagger_comp, dagger_dagger] using (hg.dagger_map.post (dagger f)).dagger_map

theorem hilbertSchmidt_id_iff (cylinders : bordisms.CylinderSemigroup)
    (X : CBU.{w} bordisms partitionFunction traceFolds) :
    IsHilbertSchmidt cylinders (𝟙 X) ↔ IsFiniteDimensional cylinders X := by
  rw [IsHilbertSchmidt, hsNormSq_id, IsFiniteDimensional]

theorem rightDual_iff_hilbertSchmidt_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (HasRightDual X) ↔ IsHilbertSchmidt cylinders (𝟙 X) :=
  (hasRightDual_iff symmetricLaws boundaryGeometry X).trans (hilbertSchmidt_id_iff cylinders X).symm

theorem leftDual_iff_hilbertSchmidt_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    Nonempty (HasLeftDual X) ↔ IsHilbertSchmidt cylinders (𝟙 X) :=
  (hasLeftDual_iff symmetricLaws boundaryGeometry X).trans (hilbertSchmidt_id_iff cylinders X).symm

theorem hsNormSq_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    hsNormSq cylinders (tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue f g) =
      hsNormSq cylinders f * hsNormSq cylinders g := by
  rw [hsNormSq, ← tensorMap_dagger, ← tensorMap_comp]
  exact positiveTrace_tensor symmetricLaws (nonneg_dagger_square f) (nonneg_dagger_square g)

theorem IsHilbertSchmidt.tensor {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsHilbertSchmidt cylinders f) (hg : IsHilbertSchmidt cylinders g) :
    IsHilbertSchmidt cylinders (tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue f g) := by
  rw [IsHilbertSchmidt, hsNormSq_tensor]
  exact ENNReal.mul_ne_top hf hg

end Wormholes.TracePairingData.CBU
