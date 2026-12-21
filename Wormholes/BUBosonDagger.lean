module

public import Wormholes.BUCompletedTwistIso
public import Wormholes.BUTensorCoherence

/-!
# Dagger of the parity-corrected swap

The odd projector is self-adjoint. The sign on the odd-odd summand
is therefore self-adjoint too, and naturality moves it through the
inverse swap with its factors reversed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 40000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

attribute [local irreducible] tensor tensorMap dagger completedTwist

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "O[" X "]" => ((2 : ℂ)⁻¹ • (𝟙 X - completedTwist symmetricLaws boundaryGeometry sectors X))
local notation "σ[" X "," Y "]" => (𝟙 (X ⊠ Y) - (2 : ℂ) • (O[X] ⊠ₘ O[Y]))

private theorem dagger_sub_raw {X : CBU.{w} bordisms partitionFunction traceFolds} (f g : X ⟶ X) :
    dagger (f - g) = dagger f - dagger g :=
  map_sub (daggerEquiv X X) f g

private theorem star_two_complex : star (2 : ℂ) = 2 := by
  rw [← one_add_one_eq_two, star_add, star_one]

theorem oddPart_self_raw (X : CBU.{w} bordisms partitionFunction traceFolds) : dagger O[X] = O[X] := by
  rw [dagger_smul, star_inv₀, star_two_complex, dagger_sub_raw, dagger_id, completedTwist_self]

include boundaryGeometry in
private theorem swap_dagger_raw (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (tensorSwap symmetricLaws X Y).hom = (tensorSwap symmetricLaws Y X).hom := by
  rw [← tensorSwap_unitary]
  apply (cancel_epi (tensorSwap symmetricLaws X Y).hom).mp
  rw [Iso.hom_inv_id, tensorSymmetry symmetricLaws boundaryGeometry.carrier]

theorem boson_dagger_raw (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (σ[X,Y] ≫ (tensorSwap symmetricLaws X Y).hom) = σ[Y,X] ≫ (tensorSwap symmetricLaws Y X).hom := by
  rw [dagger_comp, swap_dagger_raw symmetricLaws boundaryGeometry, dagger_sub_raw, dagger_id, dagger_smul,
    star_two_complex, ← tensorMap_dagger, oddPart_self_raw, oddPart_self_raw,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
    Linear.comp_smul, Linear.smul_comp, tensorSwap_natural]

end Wormholes.TracePairingData.CBU
