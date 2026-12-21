module

public import Wormholes.BUDualizable
public import Wormholes.FullSubcategoryPairing

/-!
# The rigid symmetric monoidal category 𝒞_BU^fd

This is the full subcategory on objects with d_X < ∞, as in
(7.61)–(7.62). Section 8 identifies these with the dualizable objects.
The conjugate X̄ supplies both the left and the right dual.
We use one decomposition of X into μ-sectors to construct both
pairings.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}


/-- The property used to form the full subcategory. -/
def finiteObjects (cylinders : bordisms.CylinderSemigroup) : ObjectProperty (CBU.{w} bordisms partitionFunction
    traceFolds) :=
  IsFiniteDimensional cylinders

/-- 𝒞_BU^fd ⊂ 𝒞_BU, the full subcategory on the finite-dimensional objects. -/
abbrev CBUfd (cylinders : bordisms.CylinderSemigroup) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :=
  (finiteObjects.{w} (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) cylinders).FullSubcategory

theorem finiteObjects_monoidal :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (finiteObjects.{w} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) cylinders).IsMonoidal :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  { prop_unit := (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).finiteDimensional
      cylinders
    prop_tensor := fun _ _ => IsFiniteDimensional.tensor symmetricLaws boundaryGeometry }

@[instance_reducible] def finiteMonoidal : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  inferInstance

@[instance_reducible] def finiteSymmetric :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    SymmetricCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  letI := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  inferInstanceAs (SymmetricCategory (finiteObjects.{w} (partitionFunction := partitionFunction)
    (traceFolds := traceFolds) cylinders).FullSubcategory)

def finiteBar (X : CBUfd.{w} cylinders partitionFunction traceFolds) : CBUfd.{w} cylinders partitionFunction
    traceFolds :=
  ⟨barObject symmetricLaws boundaryGeometry.unitorLaws X.obj, IsFiniteDimensional.bar symmetricLaws
    boundaryGeometry X.property⟩

/-- Choose one decomposition per object and use coev_X and ev_X† in the two orders. -/
@[instance_reducible] def finiteRigid :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let d := fun X : CBUfd.{w} cylinders partitionFunction traceFolds => Classical.choice (atomic cylinders X.obj)
  let ft := fun X : CBUfd.{w} cylinders partitionFunction traceFolds =>
    letI := (finiteDimensional_iff cylinders (d X)).mp X.property
    Fintype.ofFinite (d X).occurrences
  { rightDual X :=
      { rightDual := finiteBar symmetricLaws boundaryGeometry X
        exact :=
          letI := ft X
          fullSubcategoryPairing (finiteObjects cylinders) (X := X)
            (Y := finiteBar symmetricLaws boundaryGeometry X)
            ((d X).rightPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
              boundaryGeometry.twistLaws) }
    leftDual X :=
      { leftDual := finiteBar symmetricLaws boundaryGeometry X
        exact :=
          letI := ft X
          fullSubcategoryPairing (finiteObjects cylinders) (X := finiteBar symmetricLaws boundaryGeometry X)
            (Y := X)
            ((d X).leftPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
              boundaryGeometry.twistLaws) } }

end Wormholes.TracePairingData.CBU
