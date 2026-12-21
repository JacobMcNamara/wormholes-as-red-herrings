module

public import Wormholes.BUPivotalTensor

/-!
# The double-dual comparisons as natural isomorphisms

Naturality of the geometric comparison and the identification of the
ratio give the components of both maps to the square of conjugation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 24000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y : CBUfd.{w} cylinders partitionFunction traceFolds}

open MonoidalCategory

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory


local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint barMap

open Functor.LaxMonoidal

attribute [local instance high] RightRigidCategory.rightDual LeftRigidCategory.leftDual

theorem finiteOrderedBar_square_map (f : X ⟶ Y) :
    ((finiteOrderedBar symmetricLaws boundaryGeometry ⋙ finiteOrderedBar symmetricLaws boundaryGeometry).map
      f).hom = conjugateMap (conjugateMap f.hom) :=
  (finiteOrderedBar_map symmetricLaws boundaryGeometry ((finiteOrderedBar symmetricLaws boundaryGeometry).map
    f)).trans
    (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) (finiteOrderedBar_map symmetricLaws
      boundaryGeometry f))

private theorem pivot_natural {A B : CBU.{w} bordisms partitionFunction traceFolds} (f : A ⟶ B)
    (p : A ⟶ conjugateObj (conjugateObj A)) (q : B ⟶ conjugateObj (conjugateObj B))
      (m : conjugateObj (conjugateObj A) ⟶ conjugateObj (conjugateObj B))
    (hp : p = daggerComparison A) (hq : q = daggerComparison B) (hm : m = conjugateMap (conjugateMap f)) :
      f ≫ q = p ≫ m := by
  rw [hp, hq, hm, geometricBarSquare_natural]

theorem daggerPivotal_natural (f : X ⟶ Y) :
    f ≫ (daggerPivotal symmetricLaws boundaryGeometry Y).hom =
      (daggerPivotal symmetricLaws boundaryGeometry X).hom ≫ (finiteOrderedBar symmetricLaws boundaryGeometry
        ⋙ finiteOrderedBar symmetricLaws boundaryGeometry).map f := by
  exact ObjectProperty.hom_ext _ (pivot_natural symmetricLaws boundaryGeometry f.hom _ _ _
    (daggerPivotal_geometric symmetricLaws boundaryGeometry X) (daggerPivotal_geometric symmetricLaws
      boundaryGeometry Y)
    (finiteOrderedBar_square_map symmetricLaws boundaryGeometry f))

def daggerPivotalIso : 𝟭 (CBUfd.{w} cylinders partitionFunction traceFolds) ≅ finiteOrderedBar symmetricLaws
    boundaryGeometry ⋙ finiteOrderedBar symmetricLaws boundaryGeometry :=
  NatIso.ofComponents (daggerPivotal symmetricLaws boundaryGeometry) (fun f =>
    daggerPivotal_natural symmetricLaws boundaryGeometry f)

theorem daggerPivotalIso_app (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (daggerPivotalIso symmetricLaws boundaryGeometry).app X = daggerPivotal symmetricLaws boundaryGeometry X :=
      rfl

def symmetricPivotalIso : 𝟭 (CBUfd.{w} cylinders partitionFunction traceFolds) ≅ finiteOrderedBar symmetricLaws
    boundaryGeometry ⋙ finiteOrderedBar symmetricLaws boundaryGeometry :=
  finiteTwistIso symmetricLaws boundaryGeometry ≪≫ daggerPivotalIso symmetricLaws boundaryGeometry

private theorem recover {K : Type*} [Category* K] {A B : K} (a b : A ≅ B) :
    (a ≪≫ b.symm) ≪≫ b = a := by
  apply Iso.ext
  simp

theorem symmetricPivotalIso_app (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (symmetricPivotalIso symmetricLaws boundaryGeometry).app X = symmetricPivotal symmetricLaws
      boundaryGeometry X := by
  rw [symmetricPivotalIso, NatIso.trans_app, daggerPivotalIso_app,
    finiteTwist_ratio]
  exact recover (symmetricPivotal symmetricLaws boundaryGeometry X)
    (daggerPivotal symmetricLaws boundaryGeometry X)

theorem daggerPivotalIso_monoidal :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (daggerPivotalIso.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).hom.IsMonoidal := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  constructor
  · exact (Category.id_comp _).trans (daggerPivotal_unit symmetricLaws boundaryGeometry partitionFunction
      traceFolds)
  · intro X Y
    exact (Category.id_comp _).trans (daggerPivotal_tensor symmetricLaws boundaryGeometry X Y)

theorem symmetricPivotalIso_monoidal :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (symmetricPivotalIso.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).hom.IsMonoidal := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteTwistIso_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := daggerPivotalIso_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds)
  exact NatTrans.IsMonoidal.comp (finiteTwistIso symmetricLaws boundaryGeometry).hom (daggerPivotalIso
    symmetricLaws boundaryGeometry).hom

end Wormholes.TracePairingData.CBU
