module

public import Wormholes.BUBarCoherence
public import Wormholes.EvaluationAdjoint

/-!
# Exchanging the outputs of coev_X for the image of a projector

The twisted exchange gives ev_X†. Identifying X with X̄̄ on the
second factor then gives the ket of the dual projector, coev_{X̄}.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A : ProjectorImage bordisms partitionFunction traceFolds}

include unitorLaws in
theorem evAdjoint_double (a : A.HSProjector) (d : A ⟶ symmetricLaws.dualObj (symmetricLaws.dualHSProjector a))
    (hd : symmetricLaws.RealizesPost (boundaryOps.double A.obj) d) :
    symmetricLaws.evAdjoint a twistLaws ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.dualObj a)) d =
      symmetricLaws.coev (symmetricLaws.dualHSProjector a) := by
  have hex := symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_twistedSwap a (symmetricLaws.dualHSProjector a) twistLaws)
    (symmetricLaws.realizesPost_tensor (symmetricLaws.dualHSProjector a) a _ _ _ d
      (symmetricLaws.realizesPost_ident _) hd)
  apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
  rw [evAdjoint, Category.assoc, symmetricLaws.outKet_comp_post (emptyRep partitionFunction traceFolds
    spatial) _ _ _ hex,
    symmetricLaws.coev_ket, symmetricLaws.coev_ket, symmetricLaws.dualHSProjector_ket]
  have h := CBU.ketHom_daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds a.ket
  rw [CBU.daggerConjugate_end] at h
  exact h.symm

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
