module

public import Wormholes.BUCoevAndEvAdjoint
public import Wormholes.BUSectorPositiveTrace
public import Wormholes.BUCoevSumTrace
public import Wormholes.BUTraceCompression
public import Wormholes.BUCategoricalDimension

/-!
# The geometric coevaluation computes the positive trace

In a finite resolution the diagonal contractions are the traces of
positive compressions to simple objects. Their sum is exactly the trace defined
on the whole completed category.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

open scoped EndOrder

private theorem compression_ne_top (cylinders : bordisms.CylinderSemigroup) (ha : A.IsMinimal)
    (a : ofProjector A ⟶ X) {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders (a ≫ f ≫ dagger a) ≠ ⊤ :=
  positiveTrace_sector_ne_top cylinders ha (nonneg_compression a hf)

theorem IsFiniteDimensional.positiveTrace_ne_top {cylinders : bordisms.CylinderSemigroup}
    (hx : IsFiniteDimensional cylinders X)
    {f : X ⟶ X} (hf : 0 ≤ End.of f) : positiveTrace cylinders f ≠ ⊤ := by
  obtain ⟨d⟩ := atomic cylinders X
  let _ := (finiteDimensional_iff cylinders d).mp hx
  let _ := Fintype.ofFinite d.occurrences
  rw [d.trace_compression cylinders hf, tsum_fintype]
  exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr
    (compression_ne_top cylinders i.val.minimal i.val.inclusion hf)).ne

private def ComputesTrace (Y : CBU.{w} bordisms partitionFunction traceFolds)
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ barObject symmetricLaws unitorLaws Y) : Prop :=
  ∀ g : Y ⟶ Y, 0 ≤ End.of g → c ≫ (g ⊠ₘ 𝟙 _) ≫ dagger c =
    ((positiveTrace cylinders g).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds)

private theorem trace_geometric (a : A.HSProjector) (ha : A.IsMinimal) :
    ComputesTrace symmetricLaws unitorLaws (ofProjector.{w} A) (barCoev symmetricLaws unitorLaws a) := by
  intro g hg
  exact barCoev_trace symmetricLaws unitorLaws a ha hg

private theorem trace_compressed
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ barObject symmetricLaws unitorLaws Y)
      (h : ComputesTrace symmetricLaws unitorLaws Y c)
    (a : Y ⟶ X) {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    c ≫ ((a ≫ f ≫ dagger a) ⊠ₘ 𝟙 _) ≫ dagger c =
      ((positiveTrace cylinders (a ≫ f ≫ dagger a)).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction
        traceFolds) :=
  h _ (nonneg_compression a hf)

private theorem trace_sum (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (h : ∀ i : d.occurrences, ComputesTrace symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (c i)) :
    ComputesTrace symmetricLaws unitorLaws X (d.coevSum symmetricLaws unitorLaws c) := by
  intro f hf
  rw [SectorResolution.coevSum_trace, d.trace_compression cylinders hf, tsum_fintype,
    ENNReal.toReal_sum (fun i _ =>
      compression_ne_top cylinders i.val.minimal i.val.inclusion hf),
    Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => trace_compressed symmetricLaws unitorLaws (c i) (h i) i.val.inclusion hf

private theorem trace_resolved (d : SectorResolution X) [Fintype d.occurrences] :
    ComputesTrace symmetricLaws unitorLaws X (d.resolvedCoev symmetricLaws unitorLaws) := by
  unfold SectorResolution.resolvedCoev
  exact trace_sum symmetricLaws unitorLaws d (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector
    cylinders i.val.minimal))
    (fun i => trace_geometric.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal)
      i.val.minimal)

theorem SectorResolution.resolvedCoev_trace (d : SectorResolution X) [Fintype d.occurrences]
    {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    d.resolvedCoev symmetricLaws unitorLaws ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (d.resolvedCoev symmetricLaws unitorLaws) =
      ((positiveTrace cylinders f).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  trace_resolved symmetricLaws unitorLaws d f hf

end Wormholes.TracePairingData.CBU
