module

public import Wormholes.BUProjectorImageDuality
public import Wormholes.BUImageConjugateEquations

/-!
# The parity of a simple object in ev_μ†

For a simple object μ, ev_μ† = (−1)^{F_μ} s_{μ,μ̄} ∘ coev_μ.
The sign comes from the twist on μ̄, which has the same parity as μ.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem cancel_left_transport {I X Y Y' : CBU.{w} bordisms partitionFunction traceFolds} (h : Y = Y')
    {p q : I ⟶ Y ⊠ X}
    (he : p ≫ ((eqToIso h).hom ⊠ₘ 𝟙 X) = q ≫ ((eqToIso h).hom ⊠ₘ 𝟙 X)) : p = q := by
  subst Y'
  change p ≫ (𝟙 Y ⊠ₘ 𝟙 X) = q ≫ (𝟙 Y ⊠ₘ 𝟙 X) at he
  rwa [tensorMap_id, Category.comp_id, Category.comp_id] at he

theorem barEvAdjoint_parity {A : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector)
    (ha : A.IsMinimal) :
    barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a = symmetricLaws.parityOf twistLaws A ha •
      (barCoev symmetricLaws unitorLaws a ≫ (tensorSwap symmetricLaws (ofProjector A)
        (barObject symmetricLaws unitorLaws (ofProjector A))).hom) := by
  apply cancel_left_transport symmetricLaws (barObject_ofProjector symmetricLaws unitorLaws a)
  rw [barEvAdjoint_map, projectedEvAdjoint_scalar symmetricLaws twistLaws a ha, Linear.smul_comp,
    Category.assoc, ← tensorSwap_natural, ← Category.assoc, barCoev_map]

end Wormholes.TracePairingData.CBU
