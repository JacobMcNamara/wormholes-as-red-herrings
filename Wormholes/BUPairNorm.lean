module

public import Wormholes.BUComparisonEquations
public import Wormholes.BUCoevNormComparison
public import Wormholes.BUMonoidal

/-!
# Unitarity from balance and normalization

A balanced solution fixes the metric on any other right dual having
the same two scalar contractions. The comparison is the canonical
mate of the identity. Its unitarity follows from equality in the
norm comparison, followed by cancellation against the coevaluation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 40000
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

attribute [local irreducible] tensorMap dagger tensor CBU.instCategory

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "𝕄" => monoidal symmetricLaws C unitorLaws


def PairNorm (p : @ExactPairing _ _ 𝕄 X Y) (r : ℂ) : Prop :=
  p.coevaluation' ≫ dagger p.coevaluation' = r • 𝟙 𝕀 ∧
    dagger p.evaluation' ≫ p.evaluation' = r • 𝟙 𝕀

def PairBalance (p : @ExactPairing _ _ 𝕄 X Y) : Prop :=
  ∀ g : Y ⟶ Y, p.coevaluation' ≫ (𝟙 X ⊠ₘ g) ≫ dagger p.coevaluation' =
    dagger p.evaluation' ≫ (g ⊠ₘ 𝟙 X) ≫ p.evaluation'

private theorem change_ev (e : Y ≅ W) (b : Y ⊠ X ⟶ 𝕀) (b' : W ⊠ X ⟶ 𝕀)
    (h : (e.inv ⊠ₘ 𝟙 X) ≫ b = b') :
    dagger b ≫ (dagger e.inv ⊠ₘ 𝟙 X) = dagger b' := by
  rw [← h, dagger_comp, ← tensorMap_dagger, dagger_id]

private theorem compare_evaluations (c : 𝕀 ⟶ X ⊠ Y) (b : Y ⊠ X ⟶ 𝕀)
    (d : 𝕀 ⟶ X ⊠ W) (a : W ⊠ X ⟶ 𝕀)
    (e : Y ≅ W) (r : ℂ)
    (h : ∀ g : Y ⟶ Y, c ≫ (𝟙 X ⊠ₘ g) ≫ dagger c =
      dagger b ≫ (g ⊠ₘ 𝟙 X) ≫ b)
    (hp : c ≫ dagger c = r • 𝟙 𝕀)
    (hq : d ≫ dagger d = r • 𝟙 𝕀) (hk : dagger a ≫ a = r • 𝟙 𝕀)
    (hc : c ≫ (𝟙 X ⊠ₘ e.hom) = d) (hb : (e.inv ⊠ₘ 𝟙 X) ≫ b = a) :
    c ≫ (𝟙 X ⊠ₘ e.hom) = c ≫ (𝟙 X ⊠ₘ dagger e.inv) := by
  refine coev_norm_compare symmetricLaws c (dagger b) e ?_ ?_ ?_
  · intro g
    rw [dagger_dagger, h]
  · rw [hc, hq, hp]
  · rw [change_ev symmetricLaws e b a hb, dagger_dagger, hk, hp]

theorem rightDualIso_unitary (p : @ExactPairing _ _ 𝕄 X Y)
    (q : @ExactPairing _ _ 𝕄 X W) (r : ℂ)
    (h : PairBalance symmetricLaws C unitorLaws p) (hp : PairNorm symmetricLaws C unitorLaws p r)
      (hq : PairNorm symmetricLaws C unitorLaws q r) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    (rightDualIso p q).inv = dagger (rightDualIso p q).hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let e := rightDualIso p q
  have he : e.hom = dagger e.inv :=
    cancel_right_coev p e.hom (dagger e.inv)
      (compare_evaluations symmetricLaws p.coevaluation' p.evaluation' q.coevaluation' q.evaluation' e r
        h hp.1 hq.1 hq.2 (rightDualIso_coev p q) (rightDualIso_ev p q))
  exact (dagger_dagger e.inv).symm.trans (congrArg dagger he.symm)

end Wormholes.TracePairingData.CBU
