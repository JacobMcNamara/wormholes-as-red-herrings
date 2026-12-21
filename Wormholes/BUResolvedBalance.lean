module

public import Wormholes.BUCoevAndEvAdjoint
public import Wormholes.BUCoevSumTrace
public import Wormholes.BUEvAdjointSumTrace
public import Wormholes.BUTraceBalance
public import Wormholes.BUCategoricalDimension

/-!
# The two traces on a finite direct sum of simple objects

The contractions of an endomorphism with coev_X and with ev_X†
agree. At the identity their common value is d_X.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU.SectorResolution

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {X : CBU.{w} bordisms partitionFunction traceFolds} (d : SectorResolution X) [Fintype d.occurrences]

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private def Balanced (Y : CBU.{w} bordisms partitionFunction traceFolds)
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ barObject symmetricLaws unitorLaws Y)
    (c' : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws Y ⊠ Y) : Prop :=
  ∀ g : Y ⟶ Y, c ≫ (g ⊠ₘ 𝟙 _) ≫ dagger c = c' ≫ (𝟙 _ ⊠ₘ g) ≫ dagger c'

private theorem geometric_balance {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    Balanced symmetricLaws unitorLaws (ofProjector.{w} A) (barCoev symmetricLaws unitorLaws a)
      (barEvAdjoint symmetricLaws unitorLaws twistLaws a) := by
  intro g
  exact barCoev_balance symmetricLaws unitorLaws twistLaws a g

private theorem sum_balance
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (c' : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (h : ∀ i : d.occurrences, Balanced symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (c i) (c' i)) :
    Balanced symmetricLaws unitorLaws X (d.coevSum symmetricLaws unitorLaws c)
      (d.evAdjointSum symmetricLaws unitorLaws c') := by
  intro f
  rw [coevSum_trace, evAdjointSum_trace]
  exact Finset.sum_congr rfl fun i _ => h i _

private theorem balanced_resolved :
    Balanced symmetricLaws unitorLaws X (d.resolvedCoev symmetricLaws unitorLaws)
      (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws) := by
  unfold resolvedCoev resolvedEvAdjoint
  exact sum_balance symmetricLaws unitorLaws d
    (fun i => barCoev.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders
      i.val.minimal))
    (fun i => geometric_balance.{w} symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders
      i.val.minimal))

theorem resolvedCoev_balance (f : X ⟶ X) :
    d.resolvedCoev symmetricLaws unitorLaws ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (d.resolvedCoev symmetricLaws unitorLaws) =
      d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws ≫ (𝟙 _ ⊠ₘ f) ≫ dagger (d.resolvedEvAdjoint
        symmetricLaws unitorLaws twistLaws) :=
  balanced_resolved symmetricLaws unitorLaws twistLaws d f

private def Normalized (Y : CBU.{w} bordisms partitionFunction traceFolds)
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ barObject symmetricLaws unitorLaws Y)
      (r : ℝ≥0∞) : Prop :=
  c ≫ dagger c = (r.toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds)

private theorem geometric_normalized {A : ProjectorImage bordisms partitionFunction traceFolds}
    (h : A.IsMinimal) :
    Normalized symmetricLaws unitorLaws (ofProjector.{w} A) (barCoev symmetricLaws unitorLaws
      (A.hsProjector cylinders h))
      (ENNReal.ofReal (A.dimension cylinders h)) := by
  rw [Normalized, ENNReal.toReal_ofReal (zero_le_one.trans (A.dimension_ge_one cylinders h))]
  exact barCoev_pairing symmetricLaws unitorLaws (A.hsProjector cylinders h)

private theorem sum_normalized
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (h : ∀ i : d.occurrences, Normalized symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (c i)
      (d.sectorDimension cylinders i)) :
    Normalized symmetricLaws unitorLaws X (d.coevSum symmetricLaws unitorLaws c) (dimension cylinders X) := by
  have he := d.coevSum_trace symmetricLaws unitorLaws c (𝟙 X)
  rw [tensorMap_id, Category.id_comp] at he
  rw [Normalized, he, dimension_eq_sum cylinders d, ENNReal.toReal_sum (fun i _ =>
    d.sectorDimension_ne_top cylinders i),
    Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.id_comp, i.val.isometry, tensorMap_id, Category.id_comp]
  exact h i

private theorem normalized_resolved : Normalized symmetricLaws unitorLaws X (d.resolvedCoev symmetricLaws
    unitorLaws) (dimension cylinders X) := by
  unfold resolvedCoev
  exact sum_normalized symmetricLaws unitorLaws d
    (fun i => barCoev.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun i => geometric_normalized.{w} symmetricLaws unitorLaws i.val.minimal)

theorem resolvedCoev_pairing :
    d.resolvedCoev symmetricLaws unitorLaws ≫ dagger (d.resolvedCoev symmetricLaws unitorLaws) =
      ((dimension cylinders X).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  normalized_resolved symmetricLaws unitorLaws d

theorem resolvedEvAdjoint_pairing :
    d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws ≫ dagger (d.resolvedEvAdjoint symmetricLaws
      unitorLaws twistLaws) =
      ((dimension cylinders X).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  simpa only [tensorMap_id, Category.id_comp, resolvedCoev_pairing] using
    (d.resolvedCoev_balance symmetricLaws unitorLaws twistLaws (𝟙 X)).symm

end Wormholes.TracePairingData.CBU.SectorResolution
