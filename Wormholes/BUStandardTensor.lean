module

public import Wormholes.BUPairNormTensor
public import Wormholes.BULeftPairNorm
public import Wormholes.BUDimensionTensor

/-!
# Tensor comparisons for standard pairings

The product pairing has the required two contractions by multiplicativity.
Consequently the canonical mate of the identity comparing the pairing
on the product with the product pairing is unitary in either direction.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 32000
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

attribute [local irreducible] CBU.instCategory tensor tensorMap dagger

local notation "𝕄" => monoidal symmetricLaws C unitorLaws

private theorem tensor_dimension (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    ((dimension cylinders (X ⊠ Y)).toReal : ℂ) =
    ((dimension cylinders X).toReal : ℂ) * ((dimension cylinders Y).toReal : ℂ) := by
  rw [dimension_tensor symmetricLaws, ENNReal.toReal_mul, Complex.ofReal_mul]

theorem right_tensor_unitary
    (p : @ExactPairing _ _ 𝕄 X Y) (q : @ExactPairing _ _ 𝕄 X' Y')
    (v : @ExactPairing _ _ 𝕄 (X ⊠ X') W)
    (hp : PairNorm symmetricLaws C unitorLaws p ((dimension cylinders X).toReal : ℂ))
    (hq : PairNorm symmetricLaws C unitorLaws q ((dimension cylinders X').toReal : ℂ))
    (hv : PairNorm symmetricLaws C unitorLaws v ((dimension cylinders (X ⊠ X')).toReal : ℂ) ∧
      PairBalance symmetricLaws C unitorLaws v) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    let e := rightDualIso v (@ExactPairing.tensor _ _ 𝕄 X X' Y Y' p q)
    e.inv = dagger e.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  have he := PairNorm.tensor symmetricLaws C unitorLaws p q _ _ hp hq
  rw [← tensor_dimension symmetricLaws X X'] at he
  exact rightDualIso_unitary symmetricLaws C unitorLaws v _ _ hv.2 hv.1 he

theorem left_tensor_unitary
    (p : @ExactPairing _ _ 𝕄 Y X) (q : @ExactPairing _ _ 𝕄 Y' X')
    (v : @ExactPairing _ _ 𝕄 W (X ⊠ X'))
    (hp : PairNorm symmetricLaws C unitorLaws p ((dimension cylinders X).toReal : ℂ))
    (hq : PairNorm symmetricLaws C unitorLaws q ((dimension cylinders X').toReal : ℂ))
    (hv : PairNorm symmetricLaws C unitorLaws v ((dimension cylinders (X ⊠ X')).toReal : ℂ) ∧
      PairBalanceLeft symmetricLaws C unitorLaws v) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    let e := leftDualIso v (@ExactPairing.tensor _ _ 𝕄 Y' Y X' X q p)
    e.inv = dagger e.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  have he := PairNorm.tensor symmetricLaws C unitorLaws q p _ _ hq hp
  rw [mul_comm, ← tensor_dimension symmetricLaws X X'] at he
  exact leftDualIso_unitary symmetricLaws C unitorLaws v _ _ hv.2 hv.1 he

end Wormholes.TracePairingData.CBU
