module

public import Wormholes.BUFiniteTwistLaws

/-!
# Comparing ev_X† and s_{X,X̄} ∘ coev_X

For X of finite categorical dimension,

    ev_X† = (1_{X̄} ⊔ θ_X) ∘ s_{X,X̄} ∘ coev_X.

Naturality of the symmetry lets us apply θ_X before the exchange.
The transpose identity lets us apply its conjugate to X̄ instead.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 28000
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
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws


private theorem compare_exchange (p q : 𝕀 ⟶ Y ⊠ X) (c : 𝕀 ⟶ Y ⊠ W)
    (i j : X ⟶ W) (hi : i ≫ dagger i = 𝟙 X)
    (hp : p ≫ (𝟙 Y ⊠ₘ i) = c) (hq : q ≫ (𝟙 Y ⊠ₘ j) = c) :
    p = q ≫ (𝟙 Y ⊠ₘ (j ≫ dagger i)) := by
  calc
    p = (p ≫ (𝟙 Y ⊠ₘ i)) ≫ (𝟙 Y ⊠ₘ dagger i) := by
      rw [Category.assoc, ← tensorMap_comp, hi, Category.id_comp, tensorMap_id, Category.comp_id]
    _ = _ := by rw [hp, ← hq, Category.assoc, ← tensorMap_comp, Category.id_comp]

theorem finiteEvAdjoint_twist (hx : IsFiniteDimensional cylinders X) :
    evAdjoint hx = swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫
      (𝟙 _ ⊠ₘ finiteTwist symmetricLaws boundaryGeometry hx) := by
  unfold finiteTwist
  exact compare_exchange symmetricLaws _ _ _ _ _ (geometricBarSquare_unitary symmetricLaws
    boundaryGeometry.unitorLaws X)
    (finiteCoev_double symmetricLaws boundaryGeometry hx) (symmetricDouble_coev symmetricLaws boundaryGeometry
      hx)

attribute [local irreducible] finiteTwist

theorem finiteEvAdjoint_twist_before_swap (hx : IsFiniteDimensional cylinders X) :
    evAdjoint hx = coev hx ≫ (finiteTwist symmetricLaws boundaryGeometry hx ⊠ₘ 𝟙 _) ≫
      (tensorSwap symmetricLaws X (conjugateObj X)).hom := by
  rw [finiteEvAdjoint_twist symmetricLaws boundaryGeometry hx, swappedCoev, Category.assoc, ← tensorSwap_natural]

theorem finiteEvAdjoint_twist_conjugate (hx : IsFiniteDimensional cylinders X) :
    evAdjoint hx = swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫
      (conjugateMap (finiteTwist symmetricLaws boundaryGeometry hx) ⊠ₘ 𝟙 _) := by
  rw [finiteEvAdjoint_twist symmetricLaws boundaryGeometry hx, swappedCoev_slide symmetricLaws
    boundaryGeometry.unitorLaws hx hx,
    finiteTwist_self]

end Wormholes.TracePairingData.CBU
