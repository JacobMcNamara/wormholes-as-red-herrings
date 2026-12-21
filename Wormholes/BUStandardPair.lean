module

public import Wormholes.BUPairNorm
public import Wormholes.BUCanonicalPair
public import Wormholes.BUFiniteBarBalance

/-!
# The standard solution of the conjugate equations for X and X̄

The contractions of coev_X and ev_X† with their adjoints give d_X,
including when X = 0. The trace identities on X and X̄ supply the
balance condition.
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


private theorem of_maps
    (p : @ExactPairing _ _ 𝕄 X Y)
    (c : 𝕀 ⟶ X ⊠ Y) (b : 𝕀 ⟶ Y ⊠ X) (r : ℂ)
    (hc : p.coevaluation' = c) (hb : p.evaluation' = dagger b)
    (hc' : c ≫ dagger c = r • 𝟙 𝕀) (hb' : b ≫ dagger b = r • 𝟙 𝕀)
    (h : ∀ g : Y ⟶ Y, c ≫ (𝟙 X ⊠ₘ g) ≫ dagger c = b ≫ (g ⊠ₘ 𝟙 X) ≫ dagger b) :
    PairNorm symmetricLaws C unitorLaws p r ∧ PairBalance symmetricLaws C unitorLaws p := by
  have aux (a : 𝕀 ⟶ X ⊠ Y) (e : Y ⊠ X ⟶ 𝕀) (ha : a = c) (he : e = dagger b) :
      (a ≫ dagger a = r • 𝟙 𝕀 ∧ dagger e ≫ e = r • 𝟙 𝕀) ∧
      ∀ g : Y ⟶ Y, a ≫ (𝟙 X ⊠ₘ g) ≫ dagger a = dagger e ≫ (g ⊠ₘ 𝟙 X) ≫ e := by
    rw [ha, he, dagger_dagger]
    exact ⟨⟨hc', hb'⟩, h⟩
  exact aux p.coevaluation' p.evaluation' hc hb

theorem SectorResolution.rightPairing_standard (d : SectorResolution X)
    [Fintype d.occurrences] :
    PairNorm symmetricLaws C unitorLaws (d.rightPairing symmetricLaws C unitorLaws twistLaws)
      ((dimension cylinders X).toReal : ℂ) ∧
      PairBalance symmetricLaws C unitorLaws (d.rightPairing symmetricLaws C unitorLaws twistLaws) := by
  refine of_maps symmetricLaws C unitorLaws (d.rightPairing symmetricLaws C unitorLaws twistLaws)
    (d.resolvedCoev symmetricLaws unitorLaws) (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws) _
    (d.rightPairing_coev_eq symmetricLaws C unitorLaws twistLaws) (d.rightPairing_ev_eq symmetricLaws C
      unitorLaws twistLaws)
    (d.resolvedCoev_pairing symmetricLaws unitorLaws) (d.resolvedEvAdjoint_pairing symmetricLaws unitorLaws
      twistLaws) ?_
  have hx : IsFiniteDimensional cylinders X := (finiteDimensional_iff cylinders d).mpr (by infer_instance)
  intro g
  have he := finiteCoev_bar_balance symmetricLaws unitorLaws twistLaws hx g
  rw [finiteCoev_eq symmetricLaws unitorLaws hx d, finiteEvAdjoint_eq symmetricLaws unitorLaws twistLaws hx
    d] at he
  exact he

theorem SectorResolution.rightPairing_compare (d : SectorResolution X) [Fintype d.occurrences]
    (q : @ExactPairing _ _ 𝕄 X Y) (hq : PairNorm symmetricLaws C unitorLaws q ((dimension cylinders X).toReal :
      ℂ)) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    (rightDualIso (d.rightPairing symmetricLaws C unitorLaws twistLaws) q).inv =
      dagger (rightDualIso (d.rightPairing symmetricLaws C unitorLaws twistLaws) q).hom :=
  rightDualIso_unitary symmetricLaws C unitorLaws _ _ _ (d.rightPairing_standard symmetricLaws C unitorLaws
    twistLaws).2
    (d.rightPairing_standard symmetricLaws C unitorLaws twistLaws).1 hq

end Wormholes.TracePairingData.CBU
