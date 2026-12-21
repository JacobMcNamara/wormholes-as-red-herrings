module

public import Wormholes.BUFiniteCoevTwist
public import Wormholes.BUFiniteTraceTensor

/-!
# The super-trace and the ordinary trace on 𝒞_BU^fd

Close f : X → X by ev_X ∘ s_{X,X̄} ∘ (f ⊔ 1_{X̄}) ∘ coev_X.
The resulting super-trace satisfies str(f) = tr(θ_X ∘ f).
This is the counterpart of (3.27)–(3.28) for objects admitting
duals. The identity precedes the choice of any fiber functor.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 21000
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

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws


attribute [local irreducible] finiteTwist finiteCoev finiteEvAdjoint
variable (hx : IsFiniteDimensional cylinders X)

/-- Close an endomorphism with the symmetry and the right evaluation. -/
def finiteSupertrace : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := sectorCoeff (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds) (𝟙 _) (𝟙 _)
    (coev hx ≫ (f ⊠ₘ 𝟙 _) ≫ (tensorSwap symmetricLaws X (conjugateObj X)).hom ≫ dagger (evAdjoint hx))
  map_add' f g := by
    rw [tensorMap_add_left, Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c f := by
    rw [tensorMap_smul_left, Linear.smul_comp, Linear.comp_smul, map_smul]
    rfl

private theorem closure (f : X ⟶ X) :
    coev hx ≫ (f ⊠ₘ 𝟙 _) ≫ (tensorSwap symmetricLaws X (conjugateObj X)).hom ≫ dagger (evAdjoint hx) =
      coev hx ≫ ((f ≫ finiteTwist symmetricLaws boundaryGeometry hx) ⊠ₘ 𝟙 _) ≫ dagger (coev hx) := by
  rw [finiteEvAdjoint_twist_before_swap symmetricLaws boundaryGeometry hx, dagger_comp,
    dagger_comp, ← tensorSwap_unitary,
    Category.assoc (tensorSwap symmetricLaws X (conjugateObj X)).inv, Iso.hom_inv_id_assoc, ← tensorMap_dagger,
      finiteTwist_self, dagger_id,
    ← Category.assoc (f ⊠ₘ 𝟙 _), ← tensorMap_comp, Category.id_comp]

theorem finiteSupertrace_eq (f : X ⟶ X) :
    finiteSupertrace symmetricLaws boundaryGeometry hx f =
      finiteTrace symmetricLaws boundaryGeometry.unitorLaws hx (f ≫ finiteTwist symmetricLaws boundaryGeometry
      hx) :=
  congrArg (sectorCoeff (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds) (𝟙 _) (𝟙 _))
    (closure symmetricLaws boundaryGeometry hx f)

theorem finiteSupertrace_spec (f : X ⟶ X) :
    coev hx ≫ (f ⊠ₘ 𝟙 _) ≫ (tensorSwap symmetricLaws X (conjugateObj X)).hom ≫ dagger (evAdjoint hx) =
      finiteSupertrace symmetricLaws boundaryGeometry hx f • 𝟙 𝕀 := by
  rw [closure, finiteSupertrace_eq, finiteTrace_spec]

theorem finiteTrace_eq_supertrace (f : X ⟶ X) :
    finiteTrace symmetricLaws boundaryGeometry.unitorLaws hx f = finiteSupertrace symmetricLaws
      boundaryGeometry hx (f ≫ finiteTwist symmetricLaws boundaryGeometry hx) := by
  rw [finiteSupertrace_eq, Category.assoc, finiteTwist_square, Category.comp_id]

theorem finiteSupertrace_cyclic (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    finiteSupertrace symmetricLaws boundaryGeometry hx (f ≫ g) = finiteSupertrace symmetricLaws
      boundaryGeometry hy (g ≫ f) := by
  rw [finiteSupertrace_eq, finiteSupertrace_eq, Category.assoc,
    finiteTrace_cyclic symmetricLaws boundaryGeometry.unitorLaws hx hy, Category.assoc, ← finiteTwist_natural
      symmetricLaws boundaryGeometry hx hy,
    Category.assoc]

theorem finiteSupertrace_tensor (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ X) (g : Y ⟶ Y) :
    finiteSupertrace symmetricLaws boundaryGeometry (hx.tensor symmetricLaws boundaryGeometry hy) (f ⊠ₘ g) =
      finiteSupertrace symmetricLaws boundaryGeometry hx f * finiteSupertrace symmetricLaws boundaryGeometry
        hy g := by
  rw [finiteSupertrace_eq, finiteTwist_tensor, ← tensorMap_comp, finiteSupertrace_eq,
    finiteSupertrace_eq, finiteTrace_tensor symmetricLaws boundaryGeometry.unitorLaws hx hy]

theorem finiteSupertrace_sector (ha : A.IsMinimal) (f : ofProjector.{w} A ⟶ ofProjector A) :
    let h := (sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders
    finiteSupertrace symmetricLaws boundaryGeometry h f = symmetricLaws.parityOf boundaryGeometry.twistLaws
      A ha * finiteTrace symmetricLaws boundaryGeometry.unitorLaws h f := by
  dsimp only
  rw [finiteSupertrace_eq, finiteTwist_sector symmetricLaws boundaryGeometry A ha, Linear.comp_smul,
    Category.comp_id,
    map_smul, smul_eq_mul]

end Wormholes.TracePairingData.CBU
