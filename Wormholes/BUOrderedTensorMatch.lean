module

public import Wormholes.BUBarTensorCompare
public import Wormholes.BUFiniteOrderedBar
public import Wormholes.BUFiniteBarTensor

/-!
# Agreement of the ordered conjugation comparisons

If the two comparisons agree with the conjugate factors in reverse
order, the symmetry restores the original order on both sides. The two
successive exchanges on the geometric side cancel.
-/

@[expose] public section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 12500
set_option synthInstance.maxHeartbeats 80000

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

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory
  SectorResolution.rightPairing SectorResolution.leftPairing rightDualTensorIso tensorSwap
  barTensorRevIso barTensorIso

private theorem genericIso_hom {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] [RightRigidCategory J.FullSubcategory]
    (A D : J.FullSubcategory) :
    (rightDualTensorIso A D).inv.hom = (tensorComparison A D).hom := rfl
private theorem iso_hom (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (rightDualTensorIso X Y).inv.hom = (finiteBarTensor symmetricLaws boundaryGeometry X.property
      Y.property).hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact genericIso_hom X Y

private theorem genericSwap_hom {K : Type*} [Category* K] [MonoidalCategory K] [SymmetricCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] (A D : J.FullSubcategory) :
    (β_ A D).hom.hom = (β_ A.obj D.obj).hom := rfl

private theorem beta_hom (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    (β_ (finiteBar symmetricLaws boundaryGeometry X) (finiteBar symmetricLaws boundaryGeometry Y)).hom.hom =
      (tensorSwap symmetricLaws (barObject symmetricLaws boundaryGeometry.unitorLaws X.obj)
        (barObject symmetricLaws boundaryGeometry.unitorLaws Y.obj)).hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  exact genericSwap_hom (finiteBar symmetricLaws boundaryGeometry X) (finiteBar symmetricLaws boundaryGeometry Y)

private theorem underlying_comp {K : Type*} [Category* K] {J : ObjectProperty K}
    {A B D : J.FullSubcategory} {f : A ⟶ B} {g : B ⟶ D} {s : A.obj ⟶ B.obj} {t : B.obj ⟶ D.obj}
    (hf : f.hom = s) (hg : g.hom = t) : (f ≫ g).hom = s ≫ t := by
  rw [ObjectProperty.FullSubcategory.comp_hom, hf, hg]

private theorem cancel_exchanges {K : Type*} [Category* K] {A B D : K}
    {f : A ⟶ B} {g : B ⟶ A} {u v : B ⟶ D} {a : A ⟶ D}
    (fg : f ≫ g = 𝟙 A) (hu : u = v) (ha : g ≫ a = v) : f ≫ u = a := by
  rw [hu, ← ha, ← Category.assoc, fg, Category.id_comp]

/-- Agreement in reverse order implies agreement of the ordinary tensor maps. -/
theorem finiteOrderedBar_match (X Y : CBUfd.{w} cylinders partitionFunction traceFolds)
    (hXY : (finiteBarTensor symmetricLaws boundaryGeometry X.property Y.property).hom =
      (barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry
        (fun A B => boundaryOps.comp (μ A B) (boundaryOps.swap (kets.bar B) (kets.bar A)))
        (fun f g => barTensor_reversed_of_ordered symmetricLaws boundaryGeometry μ hμ f g) X.obj Y.obj).hom) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) X Y).hom =
      (barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ X.obj Y.obj).hom := by
  have h := congrArg (fun v => v.hom) (finiteOrderedBar_tensor symmetricLaws boundaryGeometry X Y)
  refine h.trans ?_
  refine (underlying_comp (beta_hom symmetricLaws boundaryGeometry X Y)
    (iso_hom symmetricLaws boundaryGeometry X Y)).trans ?_
  exact cancel_exchanges
    (tensorSymmetry symmetricLaws boundaryGeometry.carrier (barObject symmetricLaws boundaryGeometry.unitorLaws
      X.obj) (barObject symmetricLaws boundaryGeometry.unitorLaws Y.obj))
    hXY (barTensorIso_from_ordered symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry μ hμ X.obj Y.obj)

end Wormholes.TracePairingData.CBU
