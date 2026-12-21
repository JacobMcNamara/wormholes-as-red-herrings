module

public import Wormholes.BUPivotalIsos
public import Wormholes.BUOrderedTensorMatch
public import Wormholes.BUBarSquareTensorTest

/-!
# Double conjugation on the tensor product of finite objects

Apply monoidality of the finite dagger comparison and forget the
finiteness witnesses. The tensor map for the square of conjugation
uses the ordered comparison twice, once at the conjugates and once
under the conjugation functor.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 18000
set_option synthInstance.maxHeartbeats 80000

section

open Functor.LaxMonoidal

private theorem underlying_double {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] (B : J.FullSubcategory ⥤ J.FullSubcategory)
    [B.Monoidal] (X Y : J.FullSubcategory)
    (x : X ⟶ B.obj (B.obj X)) (y : Y ⟶ B.obj (B.obj Y))
    (z : X ⊗ Y ⟶ B.obj (B.obj (X ⊗ Y)))
    (ht : z = (x ⊗ₘ y) ≫ μ (B ⋙ B) X Y)
    {a : X.obj ⟶ (B.obj (B.obj X)).obj} {b : Y.obj ⟶ (B.obj (B.obj Y)).obj}
    {c : X.obj ⊗ Y.obj ⟶ (B.obj (B.obj (X ⊗ Y))).obj}
    {m : (B.obj (B.obj X)).obj ⊗ (B.obj (B.obj Y)).obj ⟶ (B.obj (B.obj X ⊗ B.obj Y)).obj}
    {n : (B.obj (B.obj X ⊗ B.obj Y)).obj ⟶ (B.obj (B.obj (X ⊗ Y))).obj}
    (hx : x.hom = a) (hy : y.hom = b) (hz : z.hom = c)
    (hm : (μ B (B.obj X) (B.obj Y)).hom = m) (hn : (B.map (μ B X Y)).hom = n) :
    (a ⊗ₘ b) ≫ m ≫ n = c := by
  subst a b c m n
  exact congrArg (fun f => f.hom) ht.symm

end

universe w

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory barMap
  SectorResolution.rightPairing SectorResolution.leftPairing barTensorIso geometricBarComponent

/-- Agreement of the ordered tensor maps identifies the two routes to the
double conjugate of a finite tensor product. -/
theorem finite_dagger_tensor_raw {X Y : CBU.{w} bordisms partitionFunction traceFolds}
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (hcmp : ∀ A B : CBUfd.{w} cylinders partitionFunction traceFolds,
      letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
        finiteMonoidal symmetricLaws boundaryGeometry
      letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds)
      (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) A B).hom =
        (barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ A.obj B.obj).hom) :
    tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μ hμ X Y =
      geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (X ⊠ Y) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  let B : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨Y, hy⟩
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have hn := (finiteOrderedBar_map symmetricLaws boundaryGeometry (Functor.LaxMonoidal.μ T A B)).trans
    (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) (hcmp A B))
  exact underlying_double T A B (daggerPivotal symmetricLaws boundaryGeometry A).hom (daggerPivotal
    symmetricLaws boundaryGeometry B).hom
    (daggerPivotal symmetricLaws boundaryGeometry (A ⊗ B)).hom (daggerPivotal_tensor symmetricLaws
      boundaryGeometry A B)
    (daggerPivotal_geometric symmetricLaws boundaryGeometry A) (daggerPivotal_geometric symmetricLaws
      boundaryGeometry B)
    (daggerPivotal_geometric symmetricLaws boundaryGeometry (A ⊗ B)) (hcmp (T.obj A) (T.obj B)) hn

end Wormholes.TracePairingData.CBU
