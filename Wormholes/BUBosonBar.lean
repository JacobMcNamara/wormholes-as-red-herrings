module

public import Wormholes.BUCompletedTwistIso
public import Wormholes.BUBarMonoidal

/-!
# Conjugation preserves the parity-corrected exchange

The odd projection commutes with conjugation since its two coefficients
are real and the twist commutes with conjugation. Naturality of the tensor
comparison transports the correction on the two odd factors, and the
geometric exchange diagram then transports the swap.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 22000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)
local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders
local notation "O[" X "]" => ((2 : ℂ)⁻¹ • (𝟙 X - completedTwist symmetricLaws boundaryGeometry sectors X))
local notation "σ[" X "," Y "]" => (𝟙 (X ⊠ Y) - (2 : ℂ) • (O[X] ⊠ₘ O[Y]))

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap
  completedTwist barTensorIso tensorSwap

private theorem conjugate_sub {X Y : CBU.{w} bordisms partitionFunction traceFolds} (f g : X ⟶ Y) :
    conjugateMap (f - g) = conjugateMap f - conjugateMap g := by
  rw [eq_sub_iff_add_eq, ← barMap_add, sub_add_cancel]

private theorem conjugate_odd (X : CBU.{w} bordisms partitionFunction traceFolds) :
    conjugateMap O[X] = O[conjugateObj X] := by
  rw [barMap_smul, star_inv₀, star_ofNat, conjugate_sub symmetricLaws boundaryGeometry, barMap_id,
    completedTwist_bar]

private theorem conjugate_correction (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    σ[conjugateObj X, conjugateObj Y] ≫ (Φ X Y).hom = (Φ X Y).hom ≫ conjugateMap σ[X, Y] := by
  have ht := barTensorIso_natural symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator (fun f g =>
    h.monoidal f g) O[X] O[Y]
  rw [conjugate_odd, conjugate_odd] at ht
  rw [conjugate_sub symmetricLaws boundaryGeometry, barMap_id, barMap_smul, star_ofNat, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul, ht]

include b in
private theorem conjugate_swap (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (Φ X Y).hom ≫ conjugateMap (tensorSwap symmetricLaws X Y).hom =
      (tensorSwap symmetricLaws (conjugateObj X) (conjugateObj Y)).hom ≫ (Φ Y X).hom := by
  let _ := barFunctor_full.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
  have d := barDiagrams_of_ketLaws.{w} symmetricLaws boundaryGeometry h b partitionFunction traceFolds
  exact (𝕋).extend_bar_swap 𝔍 𝔅 Φ d.natural
    ((𝕋).bar_ext_two 𝔍 𝔅 (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws)
      (fun hx => finite_bar_closed symmetricLaws boundaryGeometry hx)
        (finiteTensorTests symmetricLaws boundaryGeometry partitionFunction traceFolds).pair) d.swap X Y

include b in
theorem boson_bar_raw (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (σ[conjugateObj X, conjugateObj Y] ≫ (tensorSwap symmetricLaws (conjugateObj X) (conjugateObj Y)).hom) ≫
      (Φ Y X).hom =
      (Φ X Y).hom ≫ conjugateMap (σ[X, Y] ≫ (tensorSwap symmetricLaws X Y).hom) := by
  rw [Category.assoc, ← conjugate_swap symmetricLaws boundaryGeometry h b, ← Category.assoc,
    conjugate_correction, Category.assoc, barMap_comp]

end Wormholes.TracePairingData.CBU
