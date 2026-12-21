module

public import Wormholes.ProjectorImageIsos

/-!
# Unit and associativity identities on represented projections

Paired boundary identifications act on product projections by restriction
of their paired multiplier. The three geometric unit-associativity
identities therefore descend to the structural projection isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

set_option maxHeartbeats 800000

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

/-- Tensoring two restricted boundary identifications restricts their
paired identification to the product of the source projections. -/
theorem tensorHom_post_val (u : boundaryOps.Iso X.obj X'.obj) (v : boundaryOps.Iso Y.obj Y'.obj)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : f.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A).comp (X.projector A))
    (hg : g.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction v A).comp
      (Y.projector A)) :
    (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f g).val =
      fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.pair u v) A).comp
        ((symmetricLaws.prod X Y).projector A) := by
  rw [TensorData.PartialComposition.tensorHom_val, hf, hg,
    symmetricLaws.ketBoundaryIsos.partialComposition.product_comp partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing _ _ X.isProjector.mem
      (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction symmetricLaws.glue traceFolds v),
    ← symmetricLaws.ketBoundaryIsos.postFamily_pair partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts symmetricLaws.coherent]
  rfl

/-- The identity of a projection is the restriction of the boundary identity. -/
theorem identity_post_val (X : ProjectorImage bordisms partitionFunction traceFolds) :
    (show supportedSubmodule partitionFunction traceFolds X X from 𝟙 X).val =
      fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.ident X.obj) A).comp
        (X.projector A) := by
  rw [symmetricLaws.ketBoundaryIsos.postFamily_ident partitionFunction symmetricLaws.posts]
  rfl

/-- Insert the empty boundary on the left of the first factor, then
associate; this equals the left unitor of the product. -/
theorem triangle_left (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc spatial.empty A B) (boundaryOps.pair (boundaryOps.unitL A)
      (boundaryOps.ident B)) =
      boundaryOps.unitL (disjointUnion.obj A B)) (x : X.HSProjector) (y : Y.HSProjector) :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y) ≫
        (symmetricLaws.assocIso (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) x y).hom =
      (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector x y) unitorLaws).hom := by
  let f := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y)
  have hf := symmetricLaws.tensorHom_post_val (boundaryOps.unitL X.obj) (boundaryOps.ident Y.obj)
    (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y) rfl (symmetricLaws.identity_post_val Y)
  have he := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.assoc spatial.empty X.obj Y.obj)
    (boundaryOps.pair (boundaryOps.unitL X.obj) (boundaryOps.ident Y.obj))
  rw [h] at he
  apply Subtype.ext
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc spatial.empty X.obj
    Y.obj) A
      ((symmetricLaws.prod (symmetricLaws.prod (identityProjector partitionFunction traceFolds spatial.empty)
        X) Y).projector A (f.val A v)) =
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.unitL (disjointUnion.obj X.obj
      Y.obj)) A ((symmetricLaws.prod X Y).projector A v)
  rw [f.property.2.1]
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc spatial.empty X.obj
    Y.obj) A
      ((symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y)).val A v) = _
  rw [hf]
  exact DFunLike.congr_fun (congrFun he.symm A) ((symmetricLaws.prod X Y).projector A v)

/-- The two ways to insert the empty boundary between two factors agree
after applying the associator. -/
theorem triangle_middle (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc A spatial.empty B) (boundaryOps.pair (boundaryOps.unitR A)
      (boundaryOps.ident B)) =
      boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitL B)) (x : X.HSProjector) (y : Y.HSProjector) :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y) ≫
        (symmetricLaws.assocIso x (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) y).hom =
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.unitLIso y unitorLaws).hom := by
  let f := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y)
  have hf := symmetricLaws.tensorHom_post_val (boundaryOps.unitR X.obj) (boundaryOps.ident Y.obj)
    (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y) rfl (symmetricLaws.identity_post_val Y)
  have hg := symmetricLaws.tensorHom_post_val (boundaryOps.ident X.obj) (boundaryOps.unitL Y.obj)
    (𝟙 X) (symmetricLaws.unitLIso y unitorLaws).hom (symmetricLaws.identity_post_val X) rfl
  have he := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.assoc X.obj spatial.empty Y.obj)
    (boundaryOps.pair (boundaryOps.unitR X.obj) (boundaryOps.ident Y.obj))
  rw [h] at he
  apply Subtype.ext
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc X.obj spatial.empty
    Y.obj) A
      ((symmetricLaws.prod (symmetricLaws.prod X (identityProjector partitionFunction traceFolds
        spatial.empty)) Y).projector A (f.val A v)) =
    (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.unitLIso y unitorLaws).hom).val A v
  rw [f.property.2.1, hg]
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc X.obj spatial.empty
    Y.obj) A
      ((symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y)).val A v) = _
  rw [hf]
  exact DFunLike.congr_fun (congrFun he.symm A) ((symmetricLaws.prod X Y).projector A v)

/-- The right unitor of a product followed by associativity equals
inserting the empty boundary on the right of its second factor. -/
theorem triangle_right (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc A B spatial.empty)
      (boundaryOps.unitR (disjointUnion.obj A B)) =
      boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitR B)) (x : X.HSProjector) (y : Y.HSProjector) :
    (symmetricLaws.unitRIso (symmetricLaws.prodHSProjector x y) unitorLaws).hom ≫
        (symmetricLaws.assocIso x y (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial)).hom =
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.unitRIso y unitorLaws).hom := by
  have hg := symmetricLaws.tensorHom_post_val (boundaryOps.ident X.obj) (boundaryOps.unitR Y.obj)
    (𝟙 X) (symmetricLaws.unitRIso y unitorLaws).hom (symmetricLaws.identity_post_val X) rfl
  have he := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.assoc X.obj Y.obj spatial.empty)
    (boundaryOps.unitR (disjointUnion.obj X.obj Y.obj))
  rw [h] at he
  apply Subtype.ext
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc X.obj Y.obj
    spatial.empty) A
      ((symmetricLaws.prod (symmetricLaws.prod X Y) (identityProjector partitionFunction traceFolds
        spatial.empty)).projector A
        ((symmetricLaws.unitRIso (symmetricLaws.prodHSProjector x y) unitorLaws).hom.val A v)) =
    (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.unitRIso y unitorLaws).hom).val A v
  rw [(symmetricLaws.unitRIso (symmetricLaws.prodHSProjector x y) unitorLaws).hom.property.2.1, hg]
  exact DFunLike.congr_fun (congrFun he.symm A) ((symmetricLaws.prod X Y).projector A v)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
