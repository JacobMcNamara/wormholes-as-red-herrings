module

public import Wormholes.BUBosonization
public import Wormholes.BUCompletedTwistIso
public import Wormholes.BUMonoidalLinear

/-!
# The auxiliary bosonic symmetry of the baby universe category

The input involution is the ratio of the two finite double identifications,
extended by normal sums. No parity or decomposition is chosen for a
general object. The original symmetry remains available throughout.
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
local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

variable (sectors₁ : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors₁
local notation "𝒫" => monoidalPreadditive symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝓛" => monoidalLinear symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "σ" => TensorPresentation.exchangeSign 𝕋 (evenPart θ) (oddPart θ) θ

attribute [local irreducible] completedTwist finiteTwist

attribute [local irreducible] CBU.instCategory

@[instance_reducible] def bosonSymmetric :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
  (𝕋).bosonSymmetric 𝒫 𝓛 θ (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors₁ f)
    (completedTwist_square symmetricLaws boundaryGeometry sectors₁) (completedTwist_tensor symmetricLaws
      boundaryGeometry sectors₁)

def bosonSwap (X Y : CBU.{w} bordisms partitionFunction traceFolds) : X ⊠ Y ≅ Y ⊠ X :=
  ((𝕋).bosonized 𝒫 𝓛 θ (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors₁ f)
    (completedTwist_square symmetricLaws boundaryGeometry sectors₁) (completedTwist_tensor symmetricLaws
      boundaryGeometry sectors₁)).swap X Y

theorem bosonSymmetric_braiding (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors₁
    β_ X Y = bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y := rfl

theorem bosonSwap_inv (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y).inv =
      (bosonSwap symmetricLaws boundaryGeometry sectors₁ Y X).hom := rfl

def bosonSign (X Y : CBU.{w} bordisms partitionFunction traceFolds) : X ⊠ Y ⟶ X ⊠ Y := σ X Y

theorem bosonSign_square (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    bosonSign symmetricLaws boundaryGeometry sectors₁ X Y ≫ bosonSign symmetricLaws boundaryGeometry sectors₁
      X Y = 𝟙 (X ⊠ Y) :=
  (𝕋).exchangeSign_involutive 𝒫 θ (completedTwist_square symmetricLaws boundaryGeometry sectors₁) X Y

theorem bosonSwap_sign (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y).hom = bosonSign symmetricLaws boundaryGeometry
      sectors₁ X Y ≫ (tensorSwap symmetricLaws X Y).hom := rfl

theorem bosonSwap_repeat (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    bosonSign symmetricLaws boundaryGeometry sectors₁ X Y ≫ (bosonSwap symmetricLaws boundaryGeometry sectors₁
      X Y).hom = (tensorSwap symmetricLaws X Y).hom := by
  rw [bosonSwap_sign, ← Category.assoc, bosonSign_square, Category.id_comp]

private theorem invariant_pair (c : 𝕀 ⟶ X ⊠ Y) :
    c ≫ bosonSign symmetricLaws boundaryGeometry sectors₁ X Y = c ≫ (θ X ⊠ₘ 𝟙 Y) :=
  (𝕋).exchangeSign_on_pair 𝒫 θ (fun f => completedTwist_natural symmetricLaws boundaryGeometry sectors₁ f)
    (completedTwist_square symmetricLaws boundaryGeometry sectors₁) (completedTwist_tensor symmetricLaws
      boundaryGeometry sectors₁)
    (completedTwist_unit symmetricLaws boundaryGeometry sectors₁) c

attribute [local semireducible] CBU.instCategory

set_option maxHeartbeats 120000 in
theorem bosonSign_eq (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    bosonSign symmetricLaws boundaryGeometry sectors₁ X Y = 𝟙 (X ⊠ Y) - (2 : ℂ) • (oddPart θ X ⊠ₘ oddPart θ Y) :=
  (𝕋).exchangeSign_eq 𝒫 𝓛 θ X Y

theorem bosonSwap_hom (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y).hom =
      (𝟙 (X ⊠ Y) - (2 : ℂ) • (oddPart θ X ⊠ₘ oddPart θ Y)) ≫ (tensorSwap symmetricLaws X Y).hom :=
  (bosonSwap_sign symmetricLaws boundaryGeometry sectors₁ X Y).trans
    (congrArg (fun f => f ≫ (tensorSwap symmetricLaws X Y).hom) (bosonSign_eq symmetricLaws boundaryGeometry
      sectors₁ X Y))

theorem bosonSwap_independent (sectors₂ : SectorRepresentatives bordisms partitionFunction traceFolds)
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    bosonSwap symmetricLaws boundaryGeometry sectors₂ X Y = bosonSwap symmetricLaws boundaryGeometry sectors₁
      X Y := by
  apply Iso.ext
  rw [bosonSwap_hom, bosonSwap_hom, oddPart, oddPart, oddPart, oddPart,
    completedTwist_independent symmetricLaws boundaryGeometry sectors₁ sectors₂ X,
      completedTwist_independent symmetricLaws boundaryGeometry sectors₁ sectors₂ Y]

theorem tensorSwap_of_bosonSwap (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (𝟙 (X ⊠ Y) - (2 : ℂ) • (oddPart θ X ⊠ₘ oddPart θ Y)) ≫ (bosonSwap symmetricLaws boundaryGeometry sectors₁
      X Y).hom =
      (tensorSwap symmetricLaws X Y).hom :=
  (congrArg (fun f => f ≫ (bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y).hom)
    (bosonSign_eq symmetricLaws boundaryGeometry sectors₁ X Y).symm).trans (bosonSwap_repeat symmetricLaws
      boundaryGeometry sectors₁ X Y)

theorem bosonSwap_pair (c : 𝕀 ⟶ X ⊠ Y) :
    c ≫ (bosonSwap symmetricLaws boundaryGeometry sectors₁ X Y).hom =
      c ≫ (θ X ⊠ₘ 𝟙 Y) ≫ (tensorSwap symmetricLaws X Y).hom := by
  rw [bosonSwap_sign, ← Category.assoc c (bosonSign symmetricLaws boundaryGeometry sectors₁ X Y),
    invariant_pair symmetricLaws boundaryGeometry sectors₁ c, Category.assoc]

end Wormholes.TracePairingData.CBU
