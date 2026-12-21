module

public import Wormholes.SectorCoevaluation

/-!
# Duals carry the same intrinsic parity

On the product supporting the coevaluation, the twist acts as the product
of the two signs. The nonzero coevaluation identifies that scalar with the
unit twist. The two signs therefore agree.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

variable (twistLaws : boundaryOps.TwistLaws)

def parityOf (X : ProjectorImage bordisms partitionFunction traceFolds) (h : X.IsMinimal) : ℂ :=
  symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural X h

theorem parityOf_sq (h : X.IsMinimal) : symmetricLaws.parityOf twistLaws X h ^ 2 = 1 :=
  symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_sq partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural X h

theorem parityOf_apply (h : X.IsMinimal) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X.obj (boundaryOps.twist X.obj) x.ket =
      symmetricLaws.parityOf twistLaws X h • x.ket :=
  symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural X h _ x.eq

theorem dual_parity (h : X.IsMinimal) :
    symmetricLaws.parityOf twistLaws (symmetricLaws.dualObj x) (symmetricLaws.dual_sector x h) =
      symmetricLaws.parityOf twistLaws X h := by
  have hprod := symmetricLaws.ketBoundaryIsos.twist_tensor partitionFunction (twistLaws.pair _ _)
    (symmetricLaws.posts.pair _ _)
    x.ket (symmetricLaws.dualHSProjector x).ket (symmetricLaws.parityOf_apply x twistLaws h)
    (symmetricLaws.parityOf_apply (symmetricLaws.dualHSProjector x) twistLaws (symmetricLaws.dual_sector x h))
  have hunit : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.twist
    spatial.empty) (spatial.emptyKet partitionFunction) =
      (1 : ℂ) • spatial.emptyKet partitionFunction := by
    rw [twistLaws.empty, one_smul]
    exact symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident _
  have he := symmetricLaws.ketBoundaryIsos.twist_scalar_eq_of_nonzero partitionFunction symmetricLaws.glue
    traceFolds twistLaws.natural
    (symmetricLaws.coev x) (symmetricLaws.coev_ne_zero x h) (spatial.emptyKet partitionFunction)
      (emptyRep partitionFunction traceFolds spatial).eq _
    (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector x)).eq hunit hprod
  calc
    _ = 1 * symmetricLaws.parityOf twistLaws (symmetricLaws.dualObj x) (symmetricLaws.dual_sector x h) :=
      (one_mul _).symm
    _ = _ := by rw [← symmetricLaws.parityOf_sq twistLaws h, sq, mul_assoc, ← he, mul_one]

def twistIso : X ≅ X :=
  symmetricLaws.ketBoundaryIsos.restrictPostIsoOfRegular partitionFunction symmetricLaws.glue traceFolds X X
    (boundaryOps.twist X.obj)
    x.ket x.ket x.eq x.eq
    (fun _ z => symmetricLaws.ketBoundaryIsos.postUnitary_twist_natural_compose partitionFunction traceFolds
      twistLaws.natural x.ket z)

theorem twistIso_scalar (h : X.IsMinimal) :
    (symmetricLaws.twistIso x twistLaws).hom = symmetricLaws.parityOf twistLaws X h • 𝟙 X := by
  apply x.outKet_injective
  rw [symmetricLaws.outKet_post x (boundaryOps.twist _) _ rfl, x.outKet_smul, x.outKet_id cylinders,
    symmetricLaws.parityOf_apply x twistLaws h]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
