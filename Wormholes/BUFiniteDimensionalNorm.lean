module

public import Wormholes.BUStandardPair
public import Wormholes.BUStandardLeftPair
public import Wormholes.BUForgetPair
public import Wormholes.BUFiniteDimensional

/-!
# Both dual pairings in the full subcategory are standard

Under the inclusion their contractions give the dimension of the object.
The balance equations hold on the legs occupied by the duals.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 65000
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

attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

-- Transfer in the abstract full subcategory so that the kernel need not
-- reduce the concrete pairing and its two triangle identities.
private theorem transfer_standard {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] {A B : J.FullSubcategory}
    (p : ExactPairing A.obj B.obj) (P : ExactPairing A.obj B.obj → Prop) (h : P p) :
    P (forgetPair (fullSubcategoryPairing J (X := A) (Y := B) p)) := h

theorem finite_right_standard (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    PairNorm symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair (X := X)
      (Y := Xᘁ) HasRightDual.exact)
      ((dimension cylinders X.obj).toReal : ℂ) ∧
    PairBalance symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair (X := X)
      (Y := Xᘁ) HasRightDual.exact) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  refine transfer_standard (A := X) (B := finiteBar symmetricLaws boundaryGeometry X)
    (d.rightPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws)
    (fun p => PairNorm symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws p
      ((dimension cylinders X.obj).toReal : ℂ) ∧
      PairBalance symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws p) ?_
  exact SectorResolution.rightPairing_standard symmetricLaws boundaryGeometry.carrier
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws d

theorem finite_left_standard (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    PairNorm symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair (X := ᘁX)
      (Y := X) HasLeftDual.exact)
      ((dimension cylinders X.obj).toReal : ℂ) ∧
    PairBalanceLeft symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair (X := ᘁX)
      (Y := X) HasLeftDual.exact) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  refine transfer_standard (A := finiteBar symmetricLaws boundaryGeometry X) (B := X)
    (d.leftPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)
    (fun p => PairNorm symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws p
      ((dimension cylinders X.obj).toReal : ℂ) ∧
      PairBalanceLeft symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws p) ?_
  exact SectorResolution.leftPairing_standard symmetricLaws boundaryGeometry.carrier
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws d

end Wormholes.TracePairingData.CBU
