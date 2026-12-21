module

public import Wormholes.BUFiniteCoevDouble
public import Wormholes.BUFiniteDualAgreement
public import Wormholes.BUSymmetricPivotal

/-!
# The pivotal structures on 𝒞_BU^fd

For each finite-dimensional X the dual is X̄. In the notation of
(8.9), coev_X : ∅ → X ⊔ X̄ and ev_X† : ∅ → X̄ ⊔ X. To specify a
comparison j_X : X → X̄̄ use the equation

    (1_{X̄} ⊔ j_X) ∘ a = coev_{X̄}.

* For `daggerPivotal` take a = ev_X†. This gives the geometric
  identification with the double conjugate (`daggerPivotal_geometric`).
* For `symmetricPivotal` take a = s_{X,X̄} ∘ coev_X. This is the
  pivotal structure for the super-trace in Appendix A.

The relation j_sym = j_† ∘ θ_X is proved in `symmetricPivotal_factor`.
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint barMap

section

variable {K : Type*} [Category* K] [MonoidalCategory K] {J : ObjectProperty K}
  [J.IsMonoidal] {A B D : J.FullSubcategory}

private theorem right_comparison (p : ExactPairing B A) (q : ExactPairing B D)
    (a : 𝟙_ K ⟶ B.obj ⊗ A.obj) (b : 𝟙_ K ⟶ B.obj ⊗ D.obj)
    (ha : p.coevaluation'.hom = a) (hb : q.coevaluation'.hom = b)
    (f : A.obj ⟶ D.obj) (hf : a ≫ (𝟙 B.obj ⊗ₘ f) = b) :
    (rightDualIso p q).hom.hom = f := by
  subst a b
  apply cancel_right_coev (forgetPair p)
  exact (rightDualIso_coev (forgetPair p) (forgetPair q)).trans hf.symm

private theorem symmetric_comparison [SymmetricCategory K]
    (p : ExactPairing A B) (q : ExactPairing B D)
    (a : 𝟙_ K ⟶ A.obj ⊗ B.obj) (b : 𝟙_ K ⟶ B.obj ⊗ D.obj)
    (ha : p.coevaluation'.hom = a) (hb : q.coevaluation'.hom = b)
    (f : A.obj ⟶ D.obj) :
    (symmetricPivot p q).hom.hom = f ↔
      (a ≫ (β_ A.obj B.obj).hom) ≫ (𝟙 B.obj ⊗ₘ f) = b := by
  subst a b
  let r := @BraidedCategory.exactPairing_swap K _ _ _ A.obj B.obj (forgetPair p)
  have h : (forgetPair p).coevaluation' ≫ (β_ A.obj B.obj).hom = r.coevaluation' := by
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding B.obj A.obj]
    rfl
  change (rightDualIso r (forgetPair q)).hom = f ↔
    ((forgetPair p).coevaluation' ≫ _) ≫ _ = (forgetPair q).coevaluation'
  rw [h]
  exact ⟨fun e => e ▸ rightDualIso_coev r (forgetPair q), fun he =>
    cancel_right_coev r _ _ ((rightDualIso_coev r (forgetPair q)).trans he.symm)⟩

end

/-- The comparison j_†(X) characterized by (1_{X̄} ⊔ j_†(X)) ∘ ev_X† = coev_{X̄}. -/
def daggerPivotal (X : CBUfd.{w} cylinders partitionFunction traceFolds) : X ≅ finiteBar symmetricLaws
    boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X) := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact rightDualIso (HasLeftDual.exact (Y := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))

/-- The comparison j_sym(X) induced by the symmetry s_{X,X̄}. -/
def symmetricPivotal (X : CBUfd.{w} cylinders partitionFunction traceFolds) : X ≅ finiteBar symmetricLaws
    boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X) := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact symmetricPivot (HasRightDual.exact (X := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))

theorem daggerPivotal_geometric (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (daggerPivotal symmetricLaws boundaryGeometry X).hom.hom = daggerComparison X.obj := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact right_comparison (HasLeftDual.exact (Y := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))
    _ _ (finite_left_coev symmetricLaws boundaryGeometry X) (finite_right_coev symmetricLaws boundaryGeometry
      (finiteBar symmetricLaws boundaryGeometry X))
    _ (finiteCoev_double symmetricLaws boundaryGeometry X.property)

theorem symmetricPivotal_eq_iff (X : CBUfd.{w} cylinders partitionFunction traceFolds)
    (f : X.obj ⟶ conjugateObj (conjugateObj X.obj)) :
    (symmetricPivotal symmetricLaws boundaryGeometry X).hom.hom = f ↔
      (coev X.property ≫ (tensorSwap symmetricLaws X.obj (conjugateObj X.obj)).hom) ≫
        (𝟙 (conjugateObj X.obj) ⊠ₘ f) =
        coev (X.property.bar symmetricLaws boundaryGeometry) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  exact symmetric_comparison (HasRightDual.exact (X := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))
    _ _ (finite_right_coev symmetricLaws boundaryGeometry X) (finite_right_coev symmetricLaws boundaryGeometry
      (finiteBar symmetricLaws boundaryGeometry X)) f

end Wormholes.TracePairingData.CBU
