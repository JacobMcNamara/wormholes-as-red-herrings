module

public import Wormholes.BUCategoricalDimension
public import Wormholes.BUTensorWeakSum

/-!
# Additivity of the positive trace over weak-star sums

Every sector coefficient preserves weak-star sums. For a family of
positive endomorphisms the real diagonal coefficients are nonnegative,
so their weighted sums can be interchanged, even when the trace is
infinite. Applied to the range projections of a decomposition, this
gives additivity of the categorical dimension.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X X' : CBU.{w} bordisms partitionFunction traceFolds} {ι : Type*}

theorem hasSum_sectorCoeff (h : IsSector μ) (a : μ ⟶ X) (b : μ ⟶ X')
    {f : ι → (X ⟶ X')} {g : X ⟶ X'}
    (hs : HasSum (fun i => weak (f i)) (weak g)) :
    HasSum (fun i => sectorCoeff h a b (f i)) (sectorCoeff h a b g) := by
  have ht := (sectorCoeff_continuous h a b).continuousAt.tendsto.comp
    (hasSum_weak_iff_weak_sum.mp hs)
  simp only [Function.comp_def, fromWeak_weak, map_sum] at ht
  exact ht

variable (cylinders : bordisms.CylinderSemigroup)

theorem SectorResolution.diagonalTrace_sum (d : SectorResolution X)
    {f : ι → (X ⟶ X)} {g : X ⟶ X}
    (hn : ∀ (j : d.occurrences) (i : ι),
      0 ≤ (sectorCoeff (d.sector cylinders j) j.val.inclusion j.val.inclusion (f i)).re)
    (hs : HasSum (fun i => weak (f i)) (weak g)) :
    d.diagonalTrace cylinders g = ∑' i, d.diagonalTrace cylinders (f i) := by
  unfold diagonalTrace
  rw [tsum_comm]
  apply tsum_congr
  intro j
  have ht := Complex.hasSum_re (hasSum_sectorCoeff (d.sector cylinders j) j.val.inclusion j.val.inclusion hs)
  rw [ENNReal.tsum_mul_left, ← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hn j) ht.summable]

open scoped EndOrder in
theorem positiveTrace_sum_nonneg {f : ι → (X ⟶ X)} {g : X ⟶ X}
    (hf : ∀ i, 0 ≤ End.of (f i)) (hs : HasSum (fun i => weak (f i)) (weak g)) :
    positiveTrace cylinders g = ∑' i, positiveTrace cylinders (f i) :=
  SectorResolution.diagonalTrace_sum cylinders (Classical.choice (atomic cylinders X))
    (fun _ i => sectorCoeff_re_nonneg _ _ (hf i)) hs

variable {Y : ι → CBU.{w} bordisms partitionFunction traceFolds}

/-- The trace preserves weak-star sums of squares, allowing different
codomains for the arrows defining the squares. -/
theorem positiveTrace_sum_squares (f : ∀ i, X ⟶ Y i) {V : CBU.{w} bordisms partitionFunction traceFolds}
    (g : X ⟶ V)
    (hs : HasSum (fun i => weak (f i ≫ dagger (f i))) (weak (g ≫ dagger g))) :
    positiveTrace cylinders (g ≫ dagger g) = ∑' i, positiveTrace cylinders (f i ≫ dagger (f i)) := by
  refine SectorResolution.diagonalTrace_sum cylinders (Classical.choice (atomic cylinders X))
    (f := fun i => f i ≫ dagger (f i)) ?_ hs
  intro j i
  rw [sectorCoeff_square, Complex.ofReal_re]
  exact sq_nonneg _

/-- A weak-star resolution of the identity by isometric images computes
the dimension of the object, with no restriction on the index set. -/
theorem dimension_of_decomposition (a : ∀ i, Y i ⟶ X)
    (ha : ∀ i, a i ≫ dagger (a i) = 𝟙 (Y i))
    (hs : HasSum (fun i => weak (dagger (a i) ≫ a i)) (weak (𝟙 X))) :
    dimension cylinders X = ∑' i, dimension cylinders (Y i) := by
  have ht := positiveTrace_sum_squares cylinders (fun i => dagger (a i)) (𝟙 X) (by
    simpa only [dagger_dagger, dagger_id, Category.id_comp] using hs)
  simp only [dagger_id, Category.id_comp, dagger_dagger] at ht
  unfold dimension
  rw [ht]
  apply tsum_congr
  intro i
  rw [← positiveTrace_cyclic, ha]

theorem dimension_sum {κ : Type w} (A : κ → CBU.{w} bordisms partitionFunction traceFolds) :
    dimension cylinders (sum A) = ∑' i, dimension cylinders (A i) :=
  dimension_of_decomposition cylinders (ιSum A) (ιSum_dagger A) (weak_sum_identity A)

end Wormholes.TracePairingData.CBU
