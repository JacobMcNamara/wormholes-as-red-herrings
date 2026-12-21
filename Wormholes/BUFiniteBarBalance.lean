module

public import Wormholes.BUFiniteConjugateEquations

/-!
# Equality of the traces on X̄

Every endomorphism of X̄ is the conjugate of one on X. Apply
the transpose identities for coev_X and ev_X† to deduce the
equality on X̄ from the equality on X.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {X : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem finiteCoev_bar_balance (g : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws
    X) :
    finiteCoev symmetricLaws unitorLaws hx ≫ (𝟙 _ ⊠ₘ g) ≫ dagger (finiteCoev symmetricLaws unitorLaws hx) =
      finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx ≫ (g ⊠ₘ 𝟙 _) ≫
        dagger (finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx) := by
  have h := finiteCoev_balance symmetricLaws unitorLaws twistLaws hx (dagger (unbarMap symmetricLaws unitorLaws
    g))
  simpa only [← Category.assoc, finiteCoev_slide symmetricLaws unitorLaws hx hx,
    finiteEvAdjoint_slide symmetricLaws unitorLaws twistLaws hx hx,
    dagger_dagger, barMap_unbarMap] using h

end Wormholes.TracePairingData.CBU
