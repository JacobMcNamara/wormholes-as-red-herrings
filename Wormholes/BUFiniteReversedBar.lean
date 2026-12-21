module

public import Wormholes.BUMateSymmetric
public import Wormholes.BUFiniteDualAgreement

/-!
# Order-reversing monoidality of finite conjugation

The dagger followed by the right mate acts on each arrow by the
geometric conjugation. The comparison with the tensor product is
the one determined by the cylinder pairings. It has no braiding in
its definition.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 35000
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


open MonoidalOpposite Functor.OplaxMonoidal

attribute [local irreducible] barMap SectorResolution.rightPairing SectorResolution.leftPairing

def finiteReversedBar : CBUfd.{w} cylinders partitionFunction traceFolds ⥤ (CBUfd.{w} cylinders
    partitionFunction traceFolds)ᴹᵒᵖ :=
  letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversed

theorem finiteReversedBar_obj (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    ((finiteReversedBar symmetricLaws boundaryGeometry).obj X).unmop = finiteBar symmetricLaws boundaryGeometry
      X := rfl

theorem finiteReversedBar_map (f : X ⟶ Y) :
    ((finiteReversedBar symmetricLaws boundaryGeometry).map f).unmop.hom =
      barMap symmetricLaws boundaryGeometry.unitorLaws f.hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  have h := congrArg (fun g => g.hom) (finite_rightMate symmetricLaws boundaryGeometry (finiteDagger f))
  have m := (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversed_map f
  exact (congrArg (fun g => g.hom) m).trans (h.trans (congrArg (barMap symmetricLaws
    boundaryGeometry.unitorLaws) (dagger_dagger f.hom)))

/-- The functor agrees with the restriction of the existing geometric bar. -/
def finiteReversedBarComparison :
    finiteReversedBar.{w} symmetricLaws boundaryGeometry ⋙ unmopFunctor _ ⋙ (finiteObjects cylinders).ι ≅
      (finiteObjects.{w} (partitionFunction := partitionFunction) (traceFolds :=
        traceFolds) cylinders).ι ⋙ barFunctor symmetricLaws boundaryGeometry.unitorLaws :=
  NatIso.ofComponents (fun X => Iso.refl (barObject symmetricLaws boundaryGeometry.unitorLaws X.obj)) (by
    intro X Y f
    change ((finiteReversedBar symmetricLaws boundaryGeometry).map f).unmop.hom ≫ 𝟙 _ =
      𝟙 _ ≫ barMap symmetricLaws boundaryGeometry.unitorLaws f.hom
    exact (Category.comp_id _).trans ((finiteReversedBar_map symmetricLaws boundaryGeometry f).trans
      (Category.id_comp _).symm))

@[instance_reducible] def finiteReversedBarMonoidal :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (finiteReversedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Monoidal := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversedMonoidal

theorem finiteReversedBar_tensor (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    letI := finiteReversedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (δ (finiteReversedBar symmetricLaws boundaryGeometry) X Y).unmop = (rightDualTensorIso X Y).hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversed_tensor X Y

theorem finiteReversedBar_unit (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    letI := finiteReversedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (η (finiteReversedBar symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds))).unmop =
      (MonoidalDaggerLaws.chosenUnit (CBUfd.{w} cylinders partitionFunction traceFolds)).hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversed_unit

theorem finiteDagger_swap (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    finiteDagger (β_ X Y).hom = (β_ Y X).hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  refine Eq.trans ?_ (SymmetricCategory.braiding_swap_eq_inv_braiding X Y).symm
  exact ObjectProperty.hom_ext _ (tensorSwap_unitary symmetricLaws X.obj Y.obj).symm

@[instance_reducible] def finiteReversedBarBraided :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    (finiteReversedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Braided := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).reversedBraided (finiteDagger_swap symmetricLaws
    boundaryGeometry)

end Wormholes.TracePairingData.CBU
