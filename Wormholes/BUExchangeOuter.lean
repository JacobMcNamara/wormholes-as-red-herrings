module

public import Wormholes.DualParity
public import Wormholes.RealizesPost

/-!
# Boundary isomorphisms used in the conjugate equations

In both (X ⊔ Y) ⊔ X and Y ⊔ (X ⊔ Y), exchange the outer factors and
apply θ_Y to the Y of the pair X ⊔ Y. For Y = X̄ and the pair prepared
by coev_X, this replaces coev_X by ev_X† on the other side of the
remaining factor. The calculation uses the symmetry, associator
and twist. `RealizesPost` identifies the maps on projector images
with those induced by these boundary isomorphisms.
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

def twistedSwap : symmetricLaws.prod X Y ⟶ symmetricLaws.prod Y X :=
  symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.twistIso y twistLaws).hom ≫ (symmetricLaws.swapIso x y).hom

def exchangeOuterLeft : symmetricLaws.prod (symmetricLaws.prod X Y) X ⟶ symmetricLaws.prod
    (symmetricLaws.prod X Y) X :=
  ((symmetricLaws.swapIso (symmetricLaws.prodHSProjector x y) x).hom ≫ symmetricLaws.tensorMap (𝟙 X)
    (symmetricLaws.twistedSwap x y twistLaws)) ≫
    (symmetricLaws.assocIso x y x).inv

def exchangeOuterRight : symmetricLaws.prod Y (symmetricLaws.prod X Y) ⟶ symmetricLaws.prod Y
    (symmetricLaws.prod X Y) :=
  ((symmetricLaws.swapIso y (symmetricLaws.prodHSProjector x y)).hom ≫ symmetricLaws.tensorMap
    (symmetricLaws.twistedSwap x y twistLaws) (𝟙 Y)) ≫
    (symmetricLaws.assocIso y x y).hom

theorem realizesPost_swap :
    symmetricLaws.RealizesPost (boundaryOps.swap X.obj Y.obj) (symmetricLaws.swapIso x y).hom := rfl

theorem realizesPost_assoc :
    symmetricLaws.RealizesPost (boundaryOps.assoc X.obj Y.obj V.obj) (symmetricLaws.assocIso x y v).hom := rfl

theorem realizesPost_twistedSwap :
    symmetricLaws.RealizesPost (boundaryOps.twistedSwap X.obj Y.obj) (symmetricLaws.twistedSwap x y twistLaws) :=
  symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_tensor x y _ (boundaryOps.twist _) _ (symmetricLaws.twistIso y twistLaws).hom
      (symmetricLaws.realizesPost_ident X) rfl)
    (symmetricLaws.realizesPost_swap x y)

theorem realizesPost_exchangeOuterLeft :
    symmetricLaws.RealizesPost (boundaryOps.exchangeOuterLeft X.obj Y.obj)
      (symmetricLaws.exchangeOuterLeft x y twistLaws) :=
  symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_swap (symmetricLaws.prodHSProjector x y) x)
      (symmetricLaws.realizesPost_tensor x (symmetricLaws.prodHSProjector x y) _ _ _ _
        (symmetricLaws.realizesPost_ident X)
        (symmetricLaws.realizesPost_twistedSwap x y twistLaws)))
    (symmetricLaws.realizesPost_reassoc x y x)

theorem realizesPost_exchangeOuterRight :
    symmetricLaws.RealizesPost (boundaryOps.exchangeOuterRight X.obj Y.obj)
      (symmetricLaws.exchangeOuterRight x y twistLaws) :=
  symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_swap y (symmetricLaws.prodHSProjector x y))
      (symmetricLaws.realizesPost_tensor (symmetricLaws.prodHSProjector x y) y _ _ _ _
        (symmetricLaws.realizesPost_twistedSwap x y twistLaws)
        (symmetricLaws.realizesPost_ident Y)))
    (symmetricLaws.realizesPost_assoc y x y)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
