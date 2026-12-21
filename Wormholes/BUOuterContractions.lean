module

public import Wormholes.BUExchangeOuter
public import Wormholes.CupInsertions

/-!
# The two contractions on the image X of a Hilbert–Schmidt projector

Insert coev_X on the left of X or the right of X̄. Exchange the outer
factors, applying θ_{X̄} to the X̄ in coev_X. Compose with the dagger
of the insertion. The two contractions give 1_X and 1_{X̄}, respectively.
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

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

theorem left_contraction_on_image :
    (symmetricLaws.insertCoevLeft x unitorLaws ≫ symmetricLaws.exchangeOuterLeft x
      (symmetricLaws.dualHSProjector x) twistLaws) ≫
      imageDagger partitionFunction traceFolds (symmetricLaws.insertCoevLeft x unitorLaws) = 𝟙 X := by
  let w := symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector x)) x
  apply x.outKet_injective
  rw [x.outKet_comp cylinders w, x.outKet_dagger cylinders w, symmetricLaws.insertCoevLeft_ket,
    symmetricLaws.outKet_comp_post x _ _ _ (symmetricLaws.realizesPost_exchangeOuterLeft x
      (symmetricLaws.dualHSProjector x) twistLaws),
    symmetricLaws.insertCoevLeft_ket, x.outKet_id cylinders]
  exact symmetricLaws.left_contraction x

theorem right_contraction_on_image :
    (symmetricLaws.insertCoevRight x unitorLaws ≫ symmetricLaws.exchangeOuterRight x
      (symmetricLaws.dualHSProjector x) twistLaws) ≫
      imageDagger partitionFunction traceFolds (symmetricLaws.insertCoevRight x unitorLaws) =
        𝟙 (symmetricLaws.dualObj x) := by
  let d := symmetricLaws.dualHSProjector x
  let w := symmetricLaws.prodHSProjector d (symmetricLaws.prodHSProjector x d)
  apply d.outKet_injective
  rw [d.outKet_comp cylinders w, d.outKet_dagger cylinders w, symmetricLaws.insertCoevRight_ket,
    symmetricLaws.outKet_comp_post d _ _ _ (symmetricLaws.realizesPost_exchangeOuterRight x d twistLaws),
      symmetricLaws.insertCoevRight_ket,
    d.outKet_id cylinders]
  exact symmetricLaws.right_contraction x

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
