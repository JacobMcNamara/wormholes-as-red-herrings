module

public import Wormholes.SectorDimension
public import Wormholes.ParityTransport
public import Wormholes.ParityProduct

/-!
# Grading of the integer dimensions

Every simple label carries a scalar twist. The tensor unit has positive
sign, and every occurrence in a fusion product has the product sign.
Thus at the level of simple objects, each pairwise coordinate isometry
already respects the grading.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

namespace SymmetricLaws
variable (symmetricLaws : boundaryOps.SymmetricLaws) (twistLaws : boundaryOps.TwistLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

def sign (i : sectors.Index) : ℂ :=
  symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural (sectors.rep i) (sectors.minimal i)

theorem sign_sq (i : sectors.Index) : symmetricLaws.sign twistLaws sectors i ^ 2 = 1 :=
  symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_sq partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural (sectors.rep i) (sectors.minimal i)

theorem sign_cases (i : sectors.Index) : symmetricLaws.sign twistLaws sectors i = 1 ∨
    symmetricLaws.sign twistLaws sectors i = -1 :=
  sq_eq_one_iff.mp (symmetricLaws.sign_sq twistLaws sectors i)

theorem sign_unit : symmetricLaws.sign twistLaws sectors (sectors.unitIndex spatial) = 1 := by
  have hu : regularL partitionFunction traceFolds (spatial.emptyKet partitionFunction) =
    (identityProjector partitionFunction traceFolds spatial.empty).projector := by
    funext A
    apply ContinuousLinearMap.ext
    exact spatial.unit_left partitionFunction traceFolds
  have hm := spatial.empty_isMinimal partitionFunction traceFolds
  refine (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_iso partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.swaps.invol twistLaws.natural
    (sectors.minimal _) hm (sectors.unitIso spatial)).trans ?_
  refine symmetricLaws.ketBoundaryIsos.twist_scalar_unique partitionFunction traceFolds hm.2.1
    (spatial.emptyKet partitionFunction) hu
    (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      _ hm _ hu) ?_
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.twist
    spatial.empty) (spatial.emptyKet partitionFunction) =
    (1 : ℂ) • spatial.emptyKet partitionFunction
  rw [twistLaws.empty, symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _
    symmetricLaws.posts.ident, one_smul]

theorem sign_fusion (i j : sectors.Index)
    (resolution : sectors.Resolution (sectors.fusionObject cylinders
      symmetricLaws.ketBoundaryIsos.partialComposition symmetricLaws.coherent.gluing i j))
    (p : resolution.pieces) :
    symmetricLaws.sign twistLaws sectors (resolution.label p) = symmetricLaws.sign twistLaws sectors i *
      symmetricLaws.sign twistLaws sectors j := by
  let Y := sectors.fusionObject cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing i j
  let V : ProjectorImage bordisms partitionFunction traceFolds := ⟨Y.obj, p.val,
    (resolution.minimal _ p.property).1.1⟩
  have hv : V.IsMinimal := (resolution.minimal _ p.property).1
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal i)
  obtain ⟨b, hb⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal j)
  obtain ⟨c, hc⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hv
  refine (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_iso partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.swaps.invol twistLaws.natural
    (sectors.minimal _) hv (resolution.iso p)).trans ?_
  refine symmetricLaws.ketBoundaryIsos.twist_scalar_unique partitionFunction traceFolds hv.2.1 c hc
    (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      _ hv _ hc) ?_
  exact symmetricLaws.ketBoundaryIsos.product_summand_twist partitionFunction traceFolds
    symmetricLaws.coherent.gluing (twistLaws.pair _ _)
    (symmetricLaws.posts.pair _ _) (twistLaws.natural _ _) (sectors.minimal i).1 (sectors.minimal j).1 hv.1
    (resolution.minimal _ p.property).2 a b c ha hb hc
    (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      _ (sectors.minimal i) a ha)
    (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      _ (sectors.minimal j) b hb)

end SymmetricLaws
end BoundaryOps
end Wormholes.TracePairingData
