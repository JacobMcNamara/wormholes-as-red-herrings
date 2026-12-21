module

public import Wormholes.BUSingletonBarTensor
public import Wormholes.BUImageBarTensor
public import Wormholes.BUImageBarMap
public import Wormholes.BUImagePost
public import Wormholes.BUImageTensor
public import Wormholes.BUBarTensorCorner

/-!
# Reversed conjugation on represented projection images

The comparison of the conjugate of an image with its geometric dual
acts by the identity on the ambient singleton. Thus the square on
projection images descends from the geometric comparison on singletons.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 48000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {A B : ProjectorImage bordisms partitionFunction traceFolds}

private theorem ambient_eqToIso {X Y : CBU.{w} bordisms partitionFunction traceFolds} (e : X = Y) :
    AmbientMap (eqToIso e).hom (eqToIso (congrArg CBU.ambient e)).hom := by
  subst Y
  exact AmbientMap.id X

theorem ambient_imageBarIso (unitorLaws : boundaryOps.UnitorLaws) (a : A.HSProjector) :
    AmbientMap (imageBarIso.{w} symmetricLaws unitorLaws a).hom
      (𝟙 (BUSum.singleton (baseObject (symmetricLaws.dualObj a)))) :=
  ambient_eqToIso (barObject_ofProjector.{w} symmetricLaws unitorLaws a)

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem singleton_square (X Y : CBUvN bordisms partitionFunction traceFolds) :
    barSumTensorRev symmetricLaws ν (BUSum.singleton.{w} X) (BUSum.singleton Y) ≫
      barSumMap symmetricLaws boundaryGeometry.unitorLaws (BUSum.tensorSingleton symmetricLaws X Y) ≫ 𝟙 _ =
    BUSum.tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue (𝟙
      (barSum kets (BUSum.singleton Y)))
      (𝟙 (barSum kets (BUSum.singleton X))) ≫
      BUSum.tensorSingleton symmetricLaws ((barVnFunctor symmetricLaws boundaryGeometry.unitorLaws
        partitionFunction traceFolds).obj Y)
        ((barVnFunctor symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds).obj X) ≫
        BUSum.amplify (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
          (ν X.obj Y.obj)) := by
  rw [Category.comp_id, BUSum.tensorMap_id, Category.id_comp]
  exact BUSum.barSumTensorRev_singleton symmetricLaws boundaryGeometry.unitorLaws ν X Y

private theorem ambient_dualProdIso (a : A.HSProjector) (b : B.HSProjector) :
    PostRestriction.{w} symmetricLaws (symmetricLaws.dualProdIso boundaryGeometry ν hν a b) (ν A.obj B.obj) :=
  ambient_imagePost symmetricLaws (X := symmetricLaws.prod (symmetricLaws.dualObj b) (symmetricLaws.dualObj a))
    (Y := symmetricLaws.dualObj (symmetricLaws.prodHSProjector a b)) (v := ν A.obj B.obj)
    (symmetricLaws.dualProdIso boundaryGeometry ν hν a b) (symmetricLaws.realizesPost_dualProdIso
      boundaryGeometry ν hν a b)

attribute [local irreducible] CBU.instCategory BUSum.instCategory

theorem imageBarTensor_square (a : A.HSProjector) (b : B.HSProjector) :
    (barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry ν hν (ofProjector.{w} A)
      (ofProjector B)).hom ≫
      barMap symmetricLaws boundaryGeometry.unitorLaws (imageTensor symmetricLaws A B).hom ≫
      (imageBarIso symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector a b)).hom =
    ((imageBarIso symmetricLaws boundaryGeometry.unitorLaws b).hom ⊠ₘ (imageBarIso symmetricLaws
      boundaryGeometry.unitorLaws a).hom) ≫
      (imageTensor symmetricLaws (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)).hom ≫
      imageMap (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom := by
  have hf := ambient_barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry ν hν
    (ofProjector.{w} A) (ofProjector B)
  have hg := (ambient_imageTensor.{w} symmetricLaws A B).bar symmetricLaws boundaryGeometry.unitorLaws
  have hh := ambient_imageBarIso.{w} symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector
    a b)
  have hi := (ambient_imageBarIso.{w} symmetricLaws boundaryGeometry.unitorLaws b).tensor
    (ambient_imageBarIso symmetricLaws boundaryGeometry.unitorLaws a)
      symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have hj := ambient_imageTensor.{w} symmetricLaws (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)
  have hk := ambient_dualProdIso.{w} symmetricLaws boundaryGeometry ν hν a b
  exact (hf.comp (hg.comp hh)).eq (hi.comp (hj.comp hk))
    (singleton_square symmetricLaws boundaryGeometry ν (baseObject A) (baseObject B))

end Wormholes.TracePairingData.CBU
