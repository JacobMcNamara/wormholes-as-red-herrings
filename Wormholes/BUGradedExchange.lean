module

public import Wormholes.BUCompletedBosonization
public import Wormholes.BUCompletedTwistBoundary
public import Wormholes.BUSignedExchangeFunctor

/-!
# Exchange in the image of the baby universe category

Use a complex-linear additive tensor functor. Its values on the
geometric twists determine the odd projectors on the boundary objects.
Preserving the auxiliary exchange is equivalent to preserving the original
exchange with the corresponding sign in the target.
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors
local notation "𝒫" => monoidalPreadditive symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝓛" => monoidalLinear symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "σ" => TensorPresentation.exchangeSign 𝕋 (evenPart θ) (oddPart θ) θ

attribute [local irreducible] completedTwist finiteTwist

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
  (A : CBU.{w} bordisms partitionFunction traceFolds ⥤ K)

local notation "pᵍ" => symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds

theorem imageOdd_boundary (B : Obj) :
    imageOdd A θ (embedding.obj (⟨B⟩ : CBUvN bordisms partitionFunction traceFolds)) =
      (2 : ℂ)⁻¹ • (𝟙 _ - A.map (embedding.map (pᵍ (boundaryOps.twist B)))) := by
  rw [imageOdd, completedTwist_embedding]

variable [A.Additive] [A.Linear ℂ]

omit [A.Additive] in
theorem imageTwist_sector (i : sectors.Index) (f : sector sectors i ⟶ X) :
    A.map f ≫ A.map (θ X) = symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors.rep i)
      (sectors.minimal i) • A.map f := by
  rw [← A.map_comp, completedTwist_apply, A.map_smul]

open MonoidalCategory Functor.LaxMonoidal

variable [MonoidalCategory K]
  (M : @Functor.Monoidal (CBU.{w} bordisms partitionFunction traceFolds) _ (monoidal symmetricLaws
    boundaryGeometry.carrier boundaryGeometry.unitorLaws) K _ _ A)

attribute [local irreducible] CBU.instCategory bosonSwap tensorSwap

include M in
theorem imageExchangeSign_involutive (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    imageExchangeSign A θ X Y ≫ imageExchangeSign A θ X Y = 𝟙 _ :=
  TensorPresentation.imageExchangeSign_square A θ 𝕋 M
    (σ X Y) ((𝕋).exchangeSign_eq 𝒫 𝓛 θ X Y)
    ((𝕋).exchangeSign_involutive 𝒫 θ (completedTwist_square symmetricLaws boundaryGeometry sectors) X Y)

theorem boson_exchange_iff_graded (X Y : CBU.{w} bordisms partitionFunction traceFolds)
    (r : A.obj X ⊗ A.obj Y ⟶ A.obj Y ⊗ A.obj X) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := M
    μ A X Y ≫ A.map (bosonSwap symmetricLaws boundaryGeometry sectors X Y).hom = r ≫ μ A Y X ↔
      μ A X Y ≫ A.map (tensorSwap symmetricLaws X Y).hom =
        imageExchangeSign A θ X Y ≫ r ≫ μ A Y X :=
  TensorPresentation.exchange_iff_image_sign A θ 𝕋 M
    (σ X Y) ((𝕋).exchangeSign_eq 𝒫 𝓛 θ X Y)
    ((𝕋).exchangeSign_involutive 𝒫 θ (completedTwist_square symmetricLaws boundaryGeometry sectors) X Y)
    (tensorSwap symmetricLaws X Y).hom (bosonSwap symmetricLaws boundaryGeometry sectors X Y).hom
      (bosonSwap_repeat symmetricLaws boundaryGeometry sectors X Y).symm r

end Wormholes.TracePairingData.CBU
