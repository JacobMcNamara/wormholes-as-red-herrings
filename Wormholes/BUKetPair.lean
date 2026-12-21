module

public import Wormholes.BUExchangeOuter
public import Wormholes.CupInsertions

/-!
# Nesting two pairs of boundaries

Move the second boundary past the entire second pair. The five maps
below use only associativity and the symmetry. No additional twist
is imposed on any of the four boundaries.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

set_option maxHeartbeats 35000
set_option synthInstance.maxHeartbeats 80000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace BoundaryOps

def nestRelabel (boundaryOps : BoundaryOps kets) (X Y V W : Obj) :
    boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj X Y) (disjointUnion.obj V W))
      (disjointUnion.obj (disjointUnion.obj X V) (disjointUnion.obj W Y)) :=
  boundaryOps.comp (boundaryOps.comp (boundaryOps.comp (boundaryOps.comp (boundaryOps.assoc
    (disjointUnion.obj X V) W Y)
    (boundaryOps.pair (boundaryOps.reassoc X V W) (boundaryOps.ident Y))) (boundaryOps.reassoc X
      (disjointUnion.obj V W) Y))
    (boundaryOps.pair (boundaryOps.ident X) (boundaryOps.swap Y (disjointUnion.obj V W))))
      (boundaryOps.assoc X Y (disjointUnion.obj V W))

namespace SymmetricLaws
variable (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {A B V W : ProjectorImage bordisms partitionFunction traceFolds}

def nestMap (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w : W.HSProjector) :
    symmetricLaws.prod (symmetricLaws.prod A B) (symmetricLaws.prod V W) ⟶ symmetricLaws.prod
      (symmetricLaws.prod A V) (symmetricLaws.prod W B) :=
  (symmetricLaws.assocIso a b (symmetricLaws.prodHSProjector v w)).hom ≫
    symmetricLaws.tensorMap (𝟙 A) (symmetricLaws.swapIso b (symmetricLaws.prodHSProjector v w)).hom ≫
    (symmetricLaws.assocIso a (symmetricLaws.prodHSProjector v w) b).inv ≫
    symmetricLaws.tensorMap (symmetricLaws.assocIso a v w).inv (𝟙 B) ≫
    (symmetricLaws.assocIso (symmetricLaws.prodHSProjector a v) w b).hom

def nestedState (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w : W.HSProjector)
    (f : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod A B)
    (g : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod V W) :
    identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod (symmetricLaws.prod A V)
      (symmetricLaws.prod W B) :=
  (symmetricLaws.unitRIso (emptyRep partitionFunction traceFolds spatial) unitorLaws).hom ≫
    symmetricLaws.tensorMap f g ≫ symmetricLaws.nestMap a b v w

theorem realizesPost_nestMap (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w : W.HSProjector) :
    symmetricLaws.RealizesPost (boundaryOps.nestRelabel A.obj B.obj V.obj W.obj)
      (symmetricLaws.nestMap a b v w) :=
  symmetricLaws.realizesPost_comp _ _ _ _ (symmetricLaws.realizesPost_assoc a b (symmetricLaws.prodHSProjector
    v w)) <|
    symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_tensor a (symmetricLaws.prodHSProjector b (symmetricLaws.prodHSProjector
        v w)) _ _ _ _
        (symmetricLaws.realizesPost_ident _) (symmetricLaws.realizesPost_swap b (symmetricLaws.prodHSProjector
          v w))) <|
    symmetricLaws.realizesPost_comp _ _ _ _ (symmetricLaws.realizesPost_reassoc a
      (symmetricLaws.prodHSProjector v w) b) <|
    symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_tensor (symmetricLaws.prodHSProjector a (symmetricLaws.prodHSProjector v
        w)) b _ _ _ _
        (symmetricLaws.realizesPost_reassoc a v w) (symmetricLaws.realizesPost_ident _))
      (symmetricLaws.realizesPost_assoc (symmetricLaws.prodHSProjector a v) w b)

end SymmetricLaws
end BoundaryOps
end Wormholes.TracePairingData
