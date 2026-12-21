module

public import Wormholes.BUCoevAndEvAdjoint
public import Wormholes.BUBarCylinder

/-!
# Cylinder limits on a finite direct sum

Sum the cylinder kets over the simple summands of X using the
inclusions into X and their conjugates. The limits are coev_X
and ev_X† in the two orders of the factors. Only the limits need
to be independent of the decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU.SectorResolution

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

private def Limit (A B : CBU.{w} bordisms partitionFunction traceFolds) (f : ℝ → (A ⟶ B)) (c : A ⟶ B) : Prop :=
  Tendsto f (𝓝[>] 0) (𝓝 c)

private theorem sum_postcomp_tendsto {κ : Type*} [Fintype κ] {A B : CBU.{w} bordisms partitionFunction
    traceFolds}
    (K : κ → CBU.{w} bordisms partitionFunction traceFolds) (f : ∀ i, ℝ → (A ⟶ K i))
    (c : ∀ i, A ⟶ K i) (j : ∀ i, K i ⟶ B)
    (h : ∀ i, Limit A (K i) (f i) (c i)) :
    Limit A B (fun s => ∑ i, f i s ≫ j i) (∑ i, c i ≫ j i) := by
  unfold Limit at *
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((postcompCLM (X := A) (j i)).continuous.tendsto (c i)).comp (h i)

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  (d : SectorResolution X) [Fintype d.occurrences]

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Sector cylinders assembled with the conjugate factor on the right. -/
def coevCylinderSum (s : ℝ) : tensorUnit spatial partitionFunction traceFolds ⟶
    X ⊠ barObject symmetricLaws unitorLaws X :=
  d.coevSum symmetricLaws unitorLaws (fun i => coevaluationCylinder symmetricLaws unitorLaws
    (i.val.obj.hsProjector cylinders i.val.minimal) s)

/-- The companion family uses the twisted exchange on each geometric sector. -/
def evAdjointCylinderSum (s : ℝ) : tensorUnit spatial partitionFunction traceFolds ⟶
    barObject symmetricLaws unitorLaws X ⊠ X :=
  d.evAdjointSum symmetricLaws unitorLaws (fun i => evaluationAdjointCylinder symmetricLaws unitorLaws
    twistLaws (i.val.obj.hsProjector cylinders i.val.minimal) s)

private theorem geometric_limit {A : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) :
    Limit (tensorUnit spatial partitionFunction traceFolds) (ofProjector.{w} A ⊠ barObject symmetricLaws
      unitorLaws (ofProjector A))
      (coevaluationCylinder symmetricLaws unitorLaws a) (barCoev symmetricLaws unitorLaws a) :=
  coevaluationCylinder_tendsto symmetricLaws unitorLaws a

private theorem coev_limit
    (f : ∀ i : d.occurrences, ℝ → (tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj)))
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (h : ∀ i, Limit _ _ (f i) (c i)) :
    Limit _ _ (fun s => d.coevSum symmetricLaws unitorLaws (fun i => f i s))
      (d.coevSum symmetricLaws unitorLaws c) :=
  sum_postcomp_tendsto (A := tensorUnit spatial partitionFunction traceFolds)
    (B := X ⊠ barObject symmetricLaws unitorLaws X)
    (fun i : d.occurrences => ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector
      i.val.obj))
    f c (fun i => i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion) h

private theorem cylinder_limit :
    Limit _ _ (d.coevCylinderSum symmetricLaws unitorLaws) (d.resolvedCoev symmetricLaws unitorLaws) := by
  unfold coevCylinderSum resolvedCoev
  exact coev_limit symmetricLaws unitorLaws d
    (fun i => coevaluationCylinder symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => geometric_limit.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))

theorem coevCylinderSum_tendsto :
    Tendsto (d.coevCylinderSum symmetricLaws unitorLaws) (𝓝[>] 0)
      (𝓝 (d.resolvedCoev symmetricLaws unitorLaws)) :=
  cylinder_limit symmetricLaws unitorLaws d

private theorem geometric_other_limit {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    Limit (tensorUnit spatial partitionFunction traceFolds) (barObject symmetricLaws unitorLaws
      (ofProjector.{w} A) ⊠ ofProjector A)
      (evaluationAdjointCylinder symmetricLaws unitorLaws twistLaws a)
        (barEvAdjoint symmetricLaws unitorLaws twistLaws a) :=
  evaluationAdjointCylinder_tendsto symmetricLaws unitorLaws twistLaws a

private theorem evAdjoint_limit
    (f : ∀ i : d.occurrences, ℝ → (tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj))
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (h : ∀ i, Limit _ _ (f i) (c i)) :
    Limit _ _ (fun s => d.evAdjointSum symmetricLaws unitorLaws (fun i => f i s))
      (d.evAdjointSum symmetricLaws unitorLaws c) :=
  sum_postcomp_tendsto (A := tensorUnit spatial partitionFunction traceFolds)
    (B := barObject symmetricLaws unitorLaws X ⊠ X)
    (fun i : d.occurrences => barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector
      i.val.obj)
    f c (fun i => barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ i.val.inclusion) h

private theorem other_cylinder_limit :
    Limit _ _ (d.evAdjointCylinderSum symmetricLaws unitorLaws twistLaws)
      (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws) := by
  unfold evAdjointCylinderSum resolvedEvAdjoint
  exact evAdjoint_limit symmetricLaws unitorLaws d
    (fun i => evaluationAdjointCylinder symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders
      i.val.minimal))
    (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => geometric_other_limit.{w} symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders
      i.val.minimal))

theorem evAdjointCylinderSum_tendsto :
    Tendsto (d.evAdjointCylinderSum symmetricLaws unitorLaws twistLaws) (𝓝[>] 0)
      (𝓝 (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws)) :=
  other_cylinder_limit symmetricLaws unitorLaws twistLaws d

end Wormholes.TracePairingData.CBU.SectorResolution
