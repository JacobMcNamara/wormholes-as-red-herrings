module

public import WStar.OrthogonalSum
public import Wormholes.BUCornerSum
public import Wormholes.BUCornerNorm

/-!
# Finite sums of orthogonal range projections

Write the direct sum as the image of a projection on Y. The finite
sums of range projections lie in the closed unit ball. On each
⟨⟨A | Y⟩⟩ they converge strongly to the projection defining the sum.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type w} {V : CBU.{w} bordisms partitionFunction traceFolds}

theorem orthogonal_partial_projector {κ : Type*} (p : κ → (V ⟶ V))
    (hid : ∀ i, p i ≫ p i = p i) (hsa : ∀ i, dagger (p i) = p i)
    (ho : ∀ i j, i ≠ j → p i ≫ p j = 0) (s : Finset κ) :
    ((∑ i ∈ s, p i) ≫ ∑ i ∈ s, p i) = ∑ i ∈ s, p i ∧
      dagger (∑ i ∈ s, p i) = ∑ i ∈ s, p i :=
  WStar.orthogonal_partial_projection p hid hsa ho s

variable (X : ι → CBU.{w} bordisms partitionFunction traceFolds)

/-- The concrete isometries exhibit an orthogonal sum in the dagger category. -/
theorem isOrthogonalSum : WStar.IsOrthogonalSum (ιSum X) where
  isometry := ιSum_dagger X
  orthogonal := ιSum_dagger_ne X
  hom_ext := sum_hom_ext X

/-- The orthogonal projection onto the direct sum of the indicated finitely many summands. -/
def partialRange (s : Finset ι) : sum X ⟶ sum X :=
  ∑ i ∈ s, dagger (ιSum X i) ≫ ιSum X i

theorem partial_projector (s : Finset ι) :
    partialRange X s ≫ partialRange X s = partialRange X s ∧ dagger (partialRange X s) = partialRange X s :=
  (isOrthogonalSum X).partial_projection s

theorem partial_norm_le (s : Finset ι) : ‖partialRange X s‖ ≤ 1 :=
  projector_norm_le _ (partial_projector X s).1 (partial_projector X s).2

def applyVector (V : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) (x : V.ambient.overlapSpace A) :
    (V ⟶ V) →ₗ[ℂ] V.ambient.overlapSpace A where
  toFun f := f.val.val A x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tendsto_partial (A : Obj) (x : (sum X).ambient.overlapSpace A) :
    Tendsto (fun s => (partialRange X s).val.val A x) atTop (𝓝 ((sum X).projector.val A x)) := by
  have h (s : Finset ι) : (partialRange X s).val.val A x =
      ∑ i ∈ s, (dagger (ιSum X i) ≫ ιSum X i).val.val A x :=
    map_sum (applyVector (sum X) A x) (fun i => dagger (ιSum X i) ≫ ιSum X i) s
  simp_rw [h]
  exact hasSum_ιSum_dagger X A x

end Wormholes.TracePairingData.CBU
