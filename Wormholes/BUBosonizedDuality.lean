module

public import Wormholes.BUCompletedBosonization
public import Wormholes.BUBosonDagger
public import Wormholes.BUFiniteSupertrace

/-!
# Evaluation and coevaluation for the symmetry (9.7)

The symmetry s_{X_b,Y_b} = (−1)^{F_X F_Y} s_{X,Y} of the bosonization
is unitary. It carries coev_X to ev_X†. Closing an endomorphism with
this symmetry gives the ordinary trace, while s_{X,Y} gives the
super-trace.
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

attribute [local irreducible] tensor barObject tensorMap dagger barMap

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors

attribute [local irreducible] completedTwist finiteTwist

local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws
local notation "sᵇ" => bosonSwap symmetricLaws boundaryGeometry sectors

attribute [local irreducible] finiteCoev finiteEvAdjoint bosonSwap

theorem bosonSwap_unitary (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (sᵇ X Y).inv = dagger (sᵇ X Y).hom := by
  rw [bosonSwap_inv, bosonSwap_hom, bosonSwap_hom]
  exact (boson_dagger_raw symmetricLaws boundaryGeometry sectors X Y).symm

theorem bosonSwap_coev (hx : 𝔍 X) :
    coev hx ≫ (sᵇ X (conjugateObj X)).hom = evAdjoint hx := by
  rw [bosonSwap_pair, completedTwist_finite symmetricLaws boundaryGeometry sectors hx,
    finiteEvAdjoint_twist_before_swap]

theorem bosonSwap_evAdjoint (hx : 𝔍 X) :
    evAdjoint hx ≫ (sᵇ (conjugateObj X) X).hom = coev hx := by
  rw [← bosonSwap_coev symmetricLaws boundaryGeometry sectors hx, Category.assoc, ← bosonSwap_inv symmetricLaws
    boundaryGeometry sectors X (conjugateObj X),
    Iso.hom_inv_id, Category.comp_id]

theorem bosonSwap_trace (hx : 𝔍 X) (f : X ⟶ X) :
    coev hx ≫ (f ⊠ₘ 𝟙 _) ≫ (sᵇ X (conjugateObj X)).hom ≫ dagger (evAdjoint hx) =
      finiteTrace symmetricLaws boundaryGeometry.unitorLaws hx f • 𝟙 𝕀 := by
  rw [← bosonSwap_coev symmetricLaws boundaryGeometry sectors hx, dagger_comp, ← bosonSwap_unitary,
    Iso.hom_inv_id_assoc, finiteTrace_spec]

end Wormholes.TracePairingData.CBU
