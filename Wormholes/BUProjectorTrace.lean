module

public import Wormholes.BUCategoricalDimension

/-!
# Trace and dimension of the range of a projection

Use the existing splitting of a self-adjoint idempotent to identify its
trace with the dimension of its image. The complementary projection then
accounts for the difference in dimensions along an isometric inclusion
without subtraction of potentially infinite traces.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

/-- The trace counts the dimension of the split image. -/
theorem positiveTrace_projector (p : X ⟶ X) (hi : p ≫ p = p) (hs : dagger p = p) :
    positiveTrace cylinders p = dimension cylinders (split p hi hs) := by
  simpa only [dimension, dagger_splitι, splitι_π, splitπ_ι] using
    (positiveTrace_cyclic cylinders (splitι p hi hs)).symm

theorem one_le_trace_projector (p : X ⟶ X) (hi : p ≫ p = p) (hs : dagger p = p)
    (hn : p ≠ 0) : 1 ≤ positiveTrace cylinders p := by
  rw [positiveTrace_projector cylinders p hi hs]
  apply one_le_dimension
  intro he
  apply hn
  rw [← splitπ_ι p hi hs, ← Category.id_comp (splitι p hi hs), he,
    Limits.zero_comp, Limits.comp_zero]

open scoped EndOrder in
theorem positiveTrace_add_complement (p : X ⟶ X) (hi : p ≫ p = p) (hs : dagger p = p) :
    positiveTrace cylinders p + positiveTrace cylinders (𝟙 X - p) = dimension cylinders X := by
  have hp : IsStarProjection (End.of p) := ⟨End.ext hi, End.ext hs⟩
  have hc : 0 ≤ End.of (𝟙 X - p) := hp.one_sub.nonneg
  rw [← positiveTrace_add cylinders hp.nonneg hc, add_comm, sub_add_cancel, dimension]

/-- An isometric inclusion and the orthogonal complement of its range
account for the full dimension of the target. -/
theorem dimension_add_complement (f : X ⟶ Y) (h : f ≫ dagger f = 𝟙 X) :
    dimension cylinders X + positiveTrace cylinders (𝟙 Y - dagger f ≫ f) = dimension cylinders Y := by
  change positiveTrace cylinders (𝟙 X) + _ = _
  rw [← h, positiveTrace_cyclic]
  apply positiveTrace_add_complement
  · rw [Category.assoc, ← Category.assoc f, h, Category.id_comp]
  · rw [dagger_comp, dagger_dagger]

theorem dimension_le_of_isometry (f : X ⟶ Y) (h : f ≫ dagger f = 𝟙 X) :
    dimension cylinders X ≤ dimension cylinders Y := by
  rw [← dimension_add_complement cylinders f h]
  exact le_self_add

theorem IsFiniteDimensional.of_isometry {cylinders : bordisms.CylinderSemigroup}
    (hy : IsFiniteDimensional cylinders Y)
    (f : X ⟶ Y) (h : f ≫ dagger f = 𝟙 X) : IsFiniteDimensional cylinders X :=
  ne_top_of_le_ne_top hy (dimension_le_of_isometry cylinders f h)

end Wormholes.TracePairingData.CBU
