module

public import Wormholes.BULeftPairNorm
public import Wormholes.BUCanonicalPair
public import Wormholes.BUFiniteBarBalance

/-!
# The standard solution for the pair X̄ and X

The coevaluation for this order is ev_X† and the evaluation is
coev_X†. The same norm and trace identities give a standard solution.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "𝕄" => monoidal symmetricLaws C unitorLaws


private theorem of_left_maps
    (p : @ExactPairing _ _ 𝕄 X Y)
    (c : 𝕀 ⟶ X ⊠ Y) (b : 𝕀 ⟶ Y ⊠ X) (r : ℂ)
    (hc : p.coevaluation' = c) (hb : p.evaluation' = dagger b)
    (hc' : c ≫ dagger c = r • 𝟙 𝕀) (hb' : b ≫ dagger b = r • 𝟙 𝕀)
    (h : ∀ g : X ⟶ X, c ≫ (g ⊠ₘ 𝟙 Y) ≫ dagger c = b ≫ (𝟙 Y ⊠ₘ g) ≫ dagger b) :
    PairNorm symmetricLaws C unitorLaws p r ∧ PairBalanceLeft symmetricLaws C unitorLaws p := by
  have aux (a : 𝕀 ⟶ X ⊠ Y) (e : Y ⊠ X ⟶ 𝕀) (ha : a = c) (he : e = dagger b) :
      (a ≫ dagger a = r • 𝟙 𝕀 ∧ dagger e ≫ e = r • 𝟙 𝕀) ∧
      ∀ g : X ⟶ X, a ≫ (g ⊠ₘ 𝟙 Y) ≫ dagger a = dagger e ≫ (𝟙 Y ⊠ₘ g) ≫ e := by
    rw [ha, he, dagger_dagger]
    exact ⟨⟨hc', hb'⟩, h⟩
  exact aux p.coevaluation' p.evaluation' hc hb

theorem SectorResolution.leftPairing_standard (d : SectorResolution X)
    [Fintype d.occurrences] :
    PairNorm symmetricLaws C unitorLaws (d.leftPairing symmetricLaws C unitorLaws twistLaws)
      ((dimension cylinders X).toReal : ℂ) ∧
      PairBalanceLeft symmetricLaws C unitorLaws (d.leftPairing symmetricLaws C unitorLaws twistLaws) := by
  refine of_left_maps symmetricLaws C unitorLaws (d.leftPairing symmetricLaws C unitorLaws twistLaws)
    (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws) (d.resolvedCoev symmetricLaws unitorLaws) _
    (d.leftPairing_coev_eq symmetricLaws C unitorLaws twistLaws) (d.leftPairing_ev_eq symmetricLaws C
      unitorLaws twistLaws)
    (d.resolvedEvAdjoint_pairing symmetricLaws unitorLaws twistLaws) (d.resolvedCoev_pairing symmetricLaws
      unitorLaws) ?_
  have hx : IsFiniteDimensional cylinders X := (finiteDimensional_iff cylinders d).mpr (by infer_instance)
  intro g
  have he := finiteCoev_bar_balance symmetricLaws unitorLaws twistLaws hx g
  rw [finiteCoev_eq symmetricLaws unitorLaws hx d, finiteEvAdjoint_eq symmetricLaws unitorLaws twistLaws hx
    d] at he
  exact he.symm

theorem SectorResolution.leftPairing_compare (d : SectorResolution X) [Fintype d.occurrences]
    (q : @ExactPairing _ _ 𝕄 Y X) (hq : PairNorm symmetricLaws C unitorLaws q ((dimension cylinders X).toReal :
      ℂ)) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    (leftDualIso (d.leftPairing symmetricLaws C unitorLaws twistLaws) q).inv =
      dagger (leftDualIso (d.leftPairing symmetricLaws C unitorLaws twistLaws) q).hom :=
  leftDualIso_unitary symmetricLaws C unitorLaws _ _ _ (d.leftPairing_standard symmetricLaws C unitorLaws
    twistLaws).2
    (d.leftPairing_standard symmetricLaws C unitorLaws twistLaws).1 hq

end Wormholes.TracePairingData.CBU
