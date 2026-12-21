module

public import Wormholes.BUPairNorm
public import Wormholes.BULeftComparisonEquations
public import Wormholes.BULeftCoevNormComparison

/-!
# Unitarity of the canonical comparison of left duals

Balance on the first leg of the coevaluation compares the two actions of the
canonical isomorphism and its inverse adjoint. Equal normalization
forces these actions to coincide, so cancellation proves unitarity.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 80000

private theorem leftDualIso_property {B : Type*} [Category* B] [MonoidalCategory B]
    {A A' D : B} (p : ExactPairing A D) (q : ExactPairing A' D)
    (M : (A ≅ A') → Prop)
    (h : ∀ e : A ≅ A', p.coevaluation' ≫ (e.hom ⊗ₘ 𝟙 D) = q.coevaluation' →
      (𝟙 D ⊗ₘ e.inv) ≫ p.evaluation' = q.evaluation' → M e) :
    M (leftDualIso p q) :=
  h _ (leftDualIso_coev p q) (leftDualIso_ev p q)

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws)
  {X Y W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] tensorMap dagger tensor CBU.instCategory

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "𝕄" => monoidal symmetricLaws C unitorLaws

def PairBalanceLeft (p : @ExactPairing _ _ 𝕄 X Y) : Prop :=
  ∀ g : X ⟶ X, p.coevaluation' ≫ (g ⊠ₘ 𝟙 Y) ≫ dagger p.coevaluation' =
    dagger p.evaluation' ≫ (𝟙 Y ⊠ₘ g) ≫ p.evaluation'

private theorem change_left_ev (e : X ≅ W) (b : Y ⊠ X ⟶ 𝕀) (b' : Y ⊠ W ⟶ 𝕀)
    (h : (𝟙 Y ⊠ₘ e.inv) ≫ b = b') :
    dagger b ≫ (𝟙 Y ⊠ₘ dagger e.inv) = dagger b' := by
  rw [← h, dagger_comp, ← tensorMap_dagger, dagger_id]

private theorem compare_left_evaluations (c : 𝕀 ⟶ X ⊠ Y) (b : Y ⊠ X ⟶ 𝕀)
    (d : 𝕀 ⟶ W ⊠ Y) (a : Y ⊠ W ⟶ 𝕀)
    (e : X ≅ W) (r : ℂ)
    (h : ∀ g : X ⟶ X, c ≫ (g ⊠ₘ 𝟙 Y) ≫ dagger c =
      dagger b ≫ (𝟙 Y ⊠ₘ g) ≫ b)
    (hp : c ≫ dagger c = r • 𝟙 𝕀)
    (hq : d ≫ dagger d = r • 𝟙 𝕀) (hk : dagger a ≫ a = r • 𝟙 𝕀)
    (hc : c ≫ (e.hom ⊠ₘ 𝟙 Y) = d) (hb : (𝟙 Y ⊠ₘ e.inv) ≫ b = a) :
    c ≫ (e.hom ⊠ₘ 𝟙 Y) = c ≫ (dagger e.inv ⊠ₘ 𝟙 Y) := by
  refine leftCoev_norm_compare symmetricLaws c (dagger b) e ?_ ?_ ?_
  · intro g
    rw [dagger_dagger, h]
  · rw [hc, hq, hp]
  · rw [change_left_ev symmetricLaws e b a hb, dagger_dagger, hk, hp]

private theorem left_unitary_of_comparison (p : @ExactPairing _ _ 𝕄 X Y)
    (q : @ExactPairing _ _ 𝕄 W Y) (r : ℂ)
    (h : PairBalanceLeft symmetricLaws C unitorLaws p) (hp : PairNorm symmetricLaws C unitorLaws p r)
      (hq : PairNorm symmetricLaws C unitorLaws q r)
    (e : X ≅ W) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    p.coevaluation' ≫ (e.hom ⊗ₘ 𝟙 Y) = q.coevaluation' →
    (𝟙 Y ⊗ₘ e.inv) ≫ p.evaluation' = q.evaluation' →
    e.inv = dagger e.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  intro hc hb
  have he : e.hom = dagger e.inv :=
    cancel_left_coev p e.hom (dagger e.inv)
      (compare_left_evaluations symmetricLaws p.coevaluation' p.evaluation' q.coevaluation' q.evaluation' e r
        h hp.1 hq.1 hq.2 hc hb)
  exact (dagger_dagger e.inv).symm.trans (congrArg dagger he.symm)

theorem leftDualIso_unitary (p : @ExactPairing _ _ 𝕄 X Y)
    (q : @ExactPairing _ _ 𝕄 W Y) (r : ℂ)
    (h : PairBalanceLeft symmetricLaws C unitorLaws p) (hp : PairNorm symmetricLaws C unitorLaws p r)
      (hq : PairNorm symmetricLaws C unitorLaws q r) :
    (@leftDualIso _ _ 𝕄 _ _ _ p q).inv = dagger (@leftDualIso _ _ 𝕄 _ _ _ p q).hom :=
  @leftDualIso_property _ _ 𝕄 X W Y p q (fun e => e.inv = dagger e.hom)
    (left_unitary_of_comparison symmetricLaws C unitorLaws p q r h hp hq)

end Wormholes.TracePairingData.CBU
