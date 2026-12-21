module

public import Wormholes.BUCStarCategory
public import Wormholes.BUKaroubi
public import Wormholes.BUWeakSum
public import WStar.Completion

/-!
# Cauchy completeness of the baby universe category

The two object operations are available before atomicity. For a small
family the sum has a diagonal support, and its inclusion maps agree
with those in the dagger Karoubi envelope. The stronger weak-star
resolution of the identity is `CBU.weak_sum_identity`.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type w} (X : ι → CBU.{w} bordisms partitionFunction traceFolds)

/-- Before compression, the inclusions already exhibit the ambient sum. -/
theorem ambient_isOrthogonalSum :
    WStar.IsOrthogonalSum (BUSum.ιSum (ambientFamily X)) where
  isometry := BUSum.ιSum_dagger _
  orthogonal := BUSum.ιSum_dagger_ne _
  hom_ext := BUSum.sum_hom_ext _

/-- The projection comparison sends the concrete isometries to the
inclusions formed by compressing the ambient Hilbert sum. -/
theorem asProjection_ιSum (i : ι) :
    projectionFunctor.map (ιSum X i) =
      WStar.Projection.sumInclusion (fun j => (X j).asProjection) (sum X).asProjection
        (BUSum.ιSum (ambientFamily X)) (ιSum_sumProj X) i := rfl

/-- The comparison takes the concrete sum to an orthogonal sum. -/
theorem asProjection_sum :
    WStar.IsOrthogonalSum (fun i => projectionFunctor.map (ιSum X i)) :=
  WStar.Projection.isOrthogonalSum (fun i => (X i).asProjection) (sum X).asProjection
    (BUSum.ιSum (ambientFamily X)) (ιSum_sumProj X) (ambient_isOrthogonalSum X)

/-- Sums and projection splittings for the abstract presentation of CBU. -/
theorem projection_isCauchyComplete :
    WStar.IsCauchyComplete.{w} (WStar.Projection (BUSum.{w} bordisms partitionFunction traceFolds)) := by
  apply WStar.Projection.isCauchyComplete
  intro α A
  let F : α → CBU.{w} bordisms partitionFunction traceFolds := fun i => ofProjectorFunctor.obj (A i)
  exact ⟨(sum F).asProjection, BUSum.ιSum (ambientFamily F),
    ambient_isOrthogonalSum F, ιSum_sumProj F⟩

/-- The concrete W*-category has all orthogonal sums in the index universe
and all images of self-adjoint idempotents. No collars are required. -/
theorem isCauchyComplete : WStar.IsCauchyComplete.{w} (CBU.{w} bordisms partitionFunction traceFolds) where
  sums _ F := ⟨sum F, ιSum F, isOrthogonalSum F⟩
  splits p hi hs := by
    obtain ⟨Y, i, r, hir, hri, rfl⟩ := splits p hi hs
    exact ⟨Y, i, hir, hri⟩

end Wormholes.TracePairingData.CBU
