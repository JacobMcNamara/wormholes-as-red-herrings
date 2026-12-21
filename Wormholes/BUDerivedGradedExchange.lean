module

public import Wormholes.BUGradedExchange

/-!
# From ordinary exchange after bosonization to graded exchange

The hypothesis refers only to the auxiliary symmetry in the source and
the target braiding. The conclusion uses the original geometric exchange.
It does not impose a separate graded exchange equation on the functor.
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

attribute [local irreducible] completedTwist finiteTwist

open MonoidalCategory Functor.LaxMonoidal

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
  [MonoidalCategory K] [BraidedCategory K]
  (A : CBU.{w} bordisms partitionFunction traceFolds ⥤ K) [A.Additive] [A.Linear ℂ]

attribute [local irreducible] CBU.instCategory tensorSwap bosonSwap

theorem graded_exchange_of_braided (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
    ∀ [_M : A.Braided], μ A X Y ≫ A.map (tensorSwap symmetricLaws X Y).hom =
      imageExchangeSign A θ X Y ≫ (β_ (A.obj X) (A.obj Y)).hom ≫ μ A Y X := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
  intro M
  apply (boson_exchange_iff_graded symmetricLaws boundaryGeometry sectors A M.toMonoidal X Y
    (β_ (A.obj X) (A.obj Y)).hom).mp
  rw [← bosonSymmetric_braiding symmetricLaws boundaryGeometry sectors]
  exact Functor.LaxBraided.braided (F := A) X Y

end Wormholes.TracePairingData.CBU
