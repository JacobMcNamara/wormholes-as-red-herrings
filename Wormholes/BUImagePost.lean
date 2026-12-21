module

public import Wormholes.BUAmbientMap
public import Wormholes.BUImageEmbedding
public import Wormholes.BUExchangeOuter

/-!
# Geometric relabelings on one-boundary projection images

Realization on the source determines both restrictions for a geometric
isomorphism. Its inverse identifies the target projection with the range
of the restricted unitary. This gives the ambient formulas for the two
unit insertions, association, and exchange.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- For an isomorphism of images, the source restriction of an ambient
isometry also determines the target restriction. -/
theorem AmbientMap.of_iso {A B : CBU.{w} bordisms partitionFunction traceFolds} (e : A ≅ B)
    (v : A.ambient ⟶ B.ambient) (hv : v ≫ BUSum.dagger v = 𝟙 A.ambient)
    (hs : e.hom.val = A.projector ≫ v) : AmbientMap e.hom v := by
  refine ⟨hs, ?_⟩
  have he : e.inv.val ≫ e.hom.val = B.projector :=
    (comp_val _ _).symm.trans (congrArg (fun g : B ⟶ B => g.val) e.inv_hom_id)
  rw [hs, ← Category.assoc, target_support] at he
  have hi : e.inv.val = B.projector ≫ BUSum.dagger v := by
    rw [← he, Category.assoc, hv, Category.comp_id]
  have hd : BUSum.dagger e.hom.val = B.projector ≫ BUSum.dagger v := by
    calc
      _ = B.projector ≫ BUSum.dagger e.hom.val := (source_support (CBU.dagger e.hom)).symm
      _ = e.inv.val ≫ A.projector := by rw [hs, BUSum.dagger_comp, A.self, ← Category.assoc, hi]
      _ = e.inv.val := target_support e.inv
      _ = _ := hi
  simpa only [BUSum.dagger_dagger, BUSum.dagger_comp, B.self] using congrArg BUSum.dagger hd

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) {X Y V : ProjectorImage bordisms partitionFunction traceFolds}

/-- Realization on the source is enough for the first restriction of any arrow. -/
theorem imagePost_src {v : boundaryOps.Iso X.obj Y.obj} {f : X ⟶ Y} (h : symmetricLaws.RealizesPost v f) :
    (imageMap.{w} f).val = (ofProjector.{w} X).projector ≫
      BUSum.amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds v) := by
  have hf : baseMap f = baseMap (𝟙 X) ≫ symmetricLaws.ketBoundaryIsos.postArrow partitionFunction
    symmetricLaws.glue traceFolds v := Subtype.ext h
  change BUSum.embedding.{w}.map (baseMap f) =
    BUSum.embedding.{w}.map (baseMap (𝟙 X)) ≫
      BUSum.embedding.{w}.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds v)
  rw [hf, Functor.map_comp]

/-- Ambient realization of a geometric isomorphism after embedding. -/
abbrev PostRestriction (e : X ≅ Y) (v : boundaryOps.Iso X.obj Y.obj) : Prop :=
  AmbientMap (imageMap.{w} e.hom)
    (BUSum.amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      v))

theorem ambient_imagePost {v : boundaryOps.Iso X.obj Y.obj} (e : X ≅ Y)
    (h : symmetricLaws.RealizesPost v e.hom) :
    PostRestriction.{w} symmetricLaws e v := by
  refine AmbientMap.of_iso (imageEmbedding.{w}.mapIso e)
    (BUSum.amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      v)) ?_ (imagePost_src symmetricLaws h)
  have hv := (BUSum.embedding.{w}.mapIso (symmetricLaws.ketBoundaryIsos.postIso partitionFunction
    symmetricLaws.glue traceFolds v)).hom_inv_id
  change BUSum.embedding.{w}.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
    traceFolds v) ≫
    BUSum.embedding.{w}.map (vNDagger partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.postArrow
      partitionFunction symmetricLaws.glue traceFolds v)) = _ at hv
  rw [BUSum.embedding_dagger] at hv
  exact hv

theorem ambient_imageUnitL (unitorLaws : boundaryOps.UnitorLaws) (x : X.HSProjector) :
    PostRestriction.{w} symmetricLaws (symmetricLaws.unitLIso x unitorLaws) (boundaryOps.unitL X.obj) :=
  ambient_imagePost symmetricLaws (X := X) (Y := symmetricLaws.prod (identityProjector partitionFunction
    traceFolds spatial.empty) X)
    (v := boundaryOps.unitL X.obj) (symmetricLaws.unitLIso x unitorLaws) rfl

theorem ambient_imageUnitR (unitorLaws : boundaryOps.UnitorLaws) (x : X.HSProjector) :
    PostRestriction.{w} symmetricLaws (symmetricLaws.unitRIso x unitorLaws) (boundaryOps.unitR X.obj) :=
  ambient_imagePost symmetricLaws (X := X) (Y := symmetricLaws.prod X (identityProjector partitionFunction
    traceFolds spatial.empty))
    (v := boundaryOps.unitR X.obj) (symmetricLaws.unitRIso x unitorLaws) rfl

theorem ambient_imageAssoc (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) :
    PostRestriction.{w} symmetricLaws (symmetricLaws.assocIso x y v) (boundaryOps.assoc X.obj Y.obj V.obj) :=
  ambient_imagePost symmetricLaws (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod X (symmetricLaws.prod Y V))
    (v := boundaryOps.assoc X.obj Y.obj V.obj) (symmetricLaws.assocIso x y v)
      (symmetricLaws.realizesPost_assoc x y v)

theorem ambient_imageSwap (x : X.HSProjector) (y : Y.HSProjector) :
    PostRestriction.{w} symmetricLaws (symmetricLaws.swapIso x y) (boundaryOps.swap X.obj Y.obj) :=
  ambient_imagePost symmetricLaws (X := symmetricLaws.prod X Y) (Y := symmetricLaws.prod Y X)
    (v := boundaryOps.swap X.obj Y.obj) (symmetricLaws.swapIso x y) (symmetricLaws.realizesPost_swap x y)

end Wormholes.TracePairingData.CBU
