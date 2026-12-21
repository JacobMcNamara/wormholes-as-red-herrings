module

public import Wormholes.BUExchangeOuter
public import Wormholes.HeadHexagon

/-!
# The hexagon on projection images

The geometric input is the hexagon for boundary identifications.
Compatibility of disjoint union with postcomposition gives the
corresponding hexagon for the morphisms between projection images.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory

namespace BoundaryOps

/-- The ordinary hexagon exchanging a product with a third boundary. -/
def Hexagon (boundaryOps : BoundaryOps kets) : Prop :=
  ∀ A B C : Obj,
    boundaryOps.swap (disjointUnion.obj A B) C =
      boundaryOps.comp
        (boundaryOps.comp
          (boundaryOps.comp
            (boundaryOps.comp (boundaryOps.assoc C A B) (boundaryOps.pair (boundaryOps.swap A C)
              (boundaryOps.ident B)))
            (boundaryOps.reassoc A C B))
          (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.swap B C)))
        (boundaryOps.assoc A B C)

namespace SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

/-- The five supported structural arrows realize the geometric hexagon path. -/
theorem realizesPost_hexagonPath {X Y V : ProjectorImage bordisms partitionFunction traceFolds}
    (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) :
    symmetricLaws.RealizesPost
      (boundaryOps.comp
        (boundaryOps.comp
          (boundaryOps.comp
            (boundaryOps.comp (boundaryOps.assoc V.obj X.obj Y.obj)
              (boundaryOps.pair (boundaryOps.swap X.obj V.obj) (boundaryOps.ident Y.obj)))
            (boundaryOps.reassoc X.obj V.obj Y.obj))
          (boundaryOps.pair (boundaryOps.ident X.obj) (boundaryOps.swap Y.obj V.obj)))
        (boundaryOps.assoc X.obj Y.obj V.obj))
      ((symmetricLaws.assocIso x y v).hom ≫
        symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.swapIso y v).hom ≫
          (symmetricLaws.assocIso x v y).inv ≫
            symmetricLaws.tensorMap (symmetricLaws.swapIso x v).hom (𝟙 Y) ≫
              (symmetricLaws.assocIso v x y).hom) :=
  symmetricLaws.realizesPost_comp _ _ _ _ (symmetricLaws.realizesPost_assoc x y v)
    (symmetricLaws.realizesPost_comp _ _ _ _
      (symmetricLaws.realizesPost_tensor x (symmetricLaws.prodHSProjector y v) _ _ _ _
        (symmetricLaws.realizesPost_ident X) (symmetricLaws.realizesPost_swap y v))
      (symmetricLaws.realizesPost_comp _ _ _ _ (symmetricLaws.realizesPost_reassoc x v y)
        (symmetricLaws.realizesPost_comp _ _ _ _
          (symmetricLaws.realizesPost_tensor (symmetricLaws.prodHSProjector x v) y _ _ _ _
            (symmetricLaws.realizesPost_swap x v) (symmetricLaws.realizesPost_ident Y))
          (symmetricLaws.realizesPost_assoc v x y))))

/-- The ordinary boundary hexagon implies the hexagon on all supported objects. -/
theorem swapHexagon_of_hexagon (h : boundaryOps.Hexagon) : symmetricLaws.SwapHexagon (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) := by
  intro X Y V x y v
  apply Subtype.ext
  have hs := symmetricLaws.realizesPost_swap (symmetricLaws.prodHSProjector x y) v
  have hp := symmetricLaws.realizesPost_hexagonPath x y v
  change _ = _ at hs hp
  erw [← h X.obj Y.obj V.obj] at hp
  exact hs.trans hp.symm

end SymmetricLaws
end BoundaryOps
end Wormholes.TracePairingData
