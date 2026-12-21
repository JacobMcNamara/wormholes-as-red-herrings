module

public import Wormholes.BUFiniteDimensionalNorm
public import Wormholes.BUForgetPair
public import Wormholes.BURepresentedDimension

/-!
# Unitary dual comparisons at the tensor unit

The duals here are selected by the rigid structure on the finite part.
We compare each with the canonical self-duality of the unit, whose coevaluation
is the inverse right unitor. Its two contractions are identities.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 55000
set_option synthInstance.maxHeartbeats 80000

section

variable {K : Type*} [Category* K] [MonoidalCategory K] (J : ObjectProperty K)
  [J.IsMonoidal] {Y : J.FullSubcategory}

private theorem transfer_right_unit (p : ExactPairing (𝟙_ J.FullSubcategory) Y)
    (adj : (Y.obj ⟶ 𝟙_ K) → (𝟙_ K ⟶ Y.obj))
    (h : let e := rightDualIso (forgetPair p) exactPairingUnit
         e.inv = adj e.hom) :
    let e := rightDualIso p exactPairingUnit
    e.inv.hom = adj e.hom.hom :=
  h

private theorem transfer_left_unit (p : ExactPairing Y (𝟙_ J.FullSubcategory))
    (adj : (Y.obj ⟶ 𝟙_ K) → (𝟙_ K ⟶ Y.obj))
    (h : let e := leftDualIso (forgetPair p) exactPairingUnit
         e.inv = adj e.hom) :
    let e := leftDualIso p exactPairingUnit
    e.inv.hom = adj e.hom.hom :=
  h

end

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

attribute [local irreducible] CBU.instCategory tensor tensorMap dagger barObject
  SectorResolution.rightPairing SectorResolution.leftPairing

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

private def UnitaryComparison {X Y : CBU.{w} bordisms partitionFunction traceFolds} (e : X ≅ Y) : Prop :=
  e.inv = dagger e.hom

private theorem right_unitor_comparison (X : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    UnitaryComparison partitionFunction traceFolds (ρ_ X).symm :=
  show UnitaryComparison partitionFunction traceFolds (insertR symmetricLaws boundaryGeometry.unitorLaws
    X) from insertR_unitary symmetricLaws boundaryGeometry.unitorLaws X

private theorem unitary_contractions {X Y : CBU.{w} bordisms partitionFunction traceFolds} (e : X ≅ Y)
    (h : UnitaryComparison partitionFunction traceFolds e) :
    e.hom ≫ dagger e.hom = 𝟙 X ∧ dagger e.inv ≫ e.inv = 𝟙 X := by
  unfold UnitaryComparison at h
  have h' : dagger e.inv = e.hom := by rw [h, dagger_dagger]
  rw [h', ← h, Iso.hom_inv_id]
  exact ⟨rfl, rfl⟩

theorem unitPair_norm :
    PairNorm symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (@exactPairingUnit
      (CBU.{w} bordisms partitionFunction traceFolds) _ 𝕄)
      ((dimension cylinders (tensorUnit spatial partitionFunction traceFolds)).toReal : ℂ) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  rw [dimension_unit cylinders spatial partitionFunction traceFolds, ENNReal.toReal_one, Complex.ofReal_one,
    PairNorm, one_smul]
  exact unitary_contractions partitionFunction traceFolds (ρ_ (𝟙_ (CBU.{w} bordisms partitionFunction
    traceFolds))).symm
    (right_unitor_comparison symmetricLaws boundaryGeometry partitionFunction traceFolds (𝟙_
      (CBU.{w} bordisms partitionFunction traceFolds)))

/-- Use the chosen right dual of the unit, explicitly selecting it from the rigid structure. -/
theorem finite_rightUnitIso_unitary :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    let p := @HasRightDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (RightRigidCategory.rightDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
    let e := rightDualIso p exactPairingUnit
    e.inv.hom = dagger e.hom.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let p := @HasRightDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (RightRigidCategory.rightDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
  have h := finite_right_standard symmetricLaws boundaryGeometry (𝟙_ (CBUfd.{w} cylinders partitionFunction
    traceFolds))
  exact transfer_right_unit (finiteObjects cylinders) p dagger
    (rightDualIso_unitary symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair p)
      exactPairingUnit _
      h.2 h.1 (unitPair_norm symmetricLaws boundaryGeometry partitionFunction traceFolds))

/-- The analogous comparison for the chosen left dual of the unit. -/
theorem finite_leftUnitIso_unitary :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    let p := @HasLeftDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (LeftRigidCategory.leftDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
    let e := leftDualIso p exactPairingUnit
    e.inv.hom = dagger e.hom.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let p := @HasLeftDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (LeftRigidCategory.leftDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
  have h := finite_left_standard symmetricLaws boundaryGeometry (𝟙_ (CBUfd.{w} cylinders partitionFunction
    traceFolds))
  exact transfer_left_unit (finiteObjects cylinders) p dagger
    (leftDualIso_unitary symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (forgetPair p)
      exactPairingUnit _
      h.2 h.1 (unitPair_norm symmetricLaws boundaryGeometry partitionFunction traceFolds))

end Wormholes.TracePairingData.CBU
