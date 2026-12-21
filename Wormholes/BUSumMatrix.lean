module

public import Wormholes.BUFiniteRanges
import Wormholes.BUCStarCategory
import WStar.Matrix

/-!
# Morphism matrices between arbitrary sums of projection images

The entries obtained from the canonical isometries determine the arrow.
Reassembling a finite rectangle of entries gives the compression by the two
finite range projections and cannot increase the operator norm.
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

/-- The component from the source summand i to the target summand j. -/
def sumEntry (f : sum X ⟶ sum Y) (i : ι) (j : κ) : X i ⟶ Y j :=
  ιSum X i ≫ f ≫ dagger (ιSum Y j)

/-- Equality of all entries detects equality of bounded morphisms. -/
theorem sumEntry_ext {f g : sum X ⟶ sum Y}
    (h : ∀ i j, sumEntry X Y f i j = sumEntry X Y g i j) : f = g :=
  (isOrthogonalSum X).entry_ext (isOrthogonalSum Y) h

/-- Extend a finite rectangular submatrix by zero outside its rectangle. -/
def finiteMatrix (a : ∀ i j, X i ⟶ Y j) (s : Finset ι) (t : Finset κ) : sum X ⟶ sum Y :=
  ∑ i ∈ s, ∑ j ∈ t, dagger (ιSum X i) ≫ a i j ≫ ιSum Y j

theorem ιSum_finiteMatrix (a : ∀ i j, X i ⟶ Y j) {s : Finset ι} (t : Finset κ)
    {i : ι} (hi : i ∈ s) :
    ιSum X i ≫ finiteMatrix X Y a s t = ∑ j ∈ t, a i j ≫ ιSum Y j :=
  (isOrthogonalSum X).inclusion_finiteMatrix (ιSum Y) a t hi

theorem sumEntry_finiteMatrix (a : ∀ i j, X i ⟶ Y j) {s : Finset ι} {t : Finset κ}
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ t) :
    sumEntry X Y (finiteMatrix X Y a s t) i j = a i j :=
  (isOrthogonalSum X).entry_finiteMatrix (isOrthogonalSum Y) a hi hj

/-- Finite truncation of an existing morphism is exactly its compression. -/
theorem finiteMatrix_entries (f : sum X ⟶ sum Y) (s : Finset ι) (t : Finset κ) :
    finiteMatrix X Y (sumEntry X Y f) s t = partialRange X s ≫ f ≫ partialRange Y t :=
  WStar.IsOrthogonalSum.finiteMatrix_entries (ιSum X) (ιSum Y) f s t

theorem finiteMatrix_entries_norm_le (f : sum X ⟶ sum Y) (s : Finset ι) (t : Finset κ) :
    ‖finiteMatrix X Y (sumEntry X Y f) s t‖ ≤ ‖f‖ :=
  (isOrthogonalSum X).finiteMatrix_entries_norm_le (isOrthogonalSum Y) f s t

end Wormholes.TracePairingData.CBU
