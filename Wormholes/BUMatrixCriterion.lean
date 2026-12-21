module

public import Wormholes.BUSumMatrix
public import Wormholes.BUFiniteCompact
import Wormholes.BUCStarCategory
import WStar.Matrix

/-!
# A norm criterion for infinite matrices of arrows

For any two families of objects the uniform bound on all finite
rectangles is necessary and sufficient for a matrix to define an arrow
between the sums. The least such bound is the norm of the arrow.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type w} (X : ι → CBU.{w} bordisms partitionFunction traceFolds) (Y : κ →
    CBU.{w} bordisms partitionFunction traceFolds)

theorem matrix_criterion (a : ∀ i j, X i ⟶ Y j) (M : ℝ) :
    (∃! f : sum X ⟶ sum Y, ‖f‖ ≤ M ∧ ∀ i j, sumEntry X Y f i j = a i j) ↔
      ∀ s t, ‖finiteMatrix X Y a s t‖ ≤ M :=
  (isOrthogonalSum X).matrix_criterion (isOrthogonalSum Y)
    (homDual (sum X) (sum Y)).toLinearEquiv (homDual (sum X) (sum Y)).norm_map a
    (fun i j => isClosed_weak_entry (ιSum X i) (dagger (ιSum Y j)) (a i j)) M

theorem exists_matrix_of_uniform_bound (a : ∀ i j, X i ⟶ Y j) {M : ℝ}
    (h : ∀ s t, ‖finiteMatrix X Y a s t‖ ≤ M) :
    ∃ f : sum X ⟶ sum Y, ‖f‖ ≤ M ∧ ∀ i j, sumEntry X Y f i j = a i j :=
  ((matrix_criterion X Y a M).mpr h).exists

theorem sum_norm_le_iff (f : sum X ⟶ sum Y) (M : ℝ) :
    ‖f‖ ≤ M ↔ ∀ s t, ‖finiteMatrix X Y (sumEntry X Y f) s t‖ ≤ M := by
  refine ⟨fun h s t => (finiteMatrix_entries_norm_le X Y f s t).trans h, fun h => ?_⟩
  obtain ⟨g,hg,he⟩ := exists_matrix_of_uniform_bound X Y _ h
  rwa [← sumEntry_ext X Y he]

theorem sumEntry_dagger (f : sum X ⟶ sum Y) (i : ι) (j : κ) :
    sumEntry Y X (dagger f) j i = dagger (sumEntry X Y f i j) :=
  WStar.IsOrthogonalSum.entry_dagger (ιSum X) (ιSum Y) f i j

end Wormholes.TracePairingData.CBU
