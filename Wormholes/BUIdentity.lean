module

public import Wormholes.BUResolution
public import Wormholes.BUTransport
public import Wormholes.BUEvaluationNatural

/-!
# Resolution of the identity functor in Section 7

The summand of index i is the composite of the bra of i with the ket
of i. The action on the direct sum is the unique map with those
restrictions. Evaluation is a unitary natural isomorphism with the
identity.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 1200000

def expansionFunctor : CBU.{max v r t} bordisms partitionFunction traceFolds ⥤ CBU.{max v r t} bordisms
    partitionFunction traceFolds :=
  Resolution.functor (expansion.{t} sectors cylinders) (resolution.{t} sectors cylinders)

def identityResolution : expansionFunctor.{t} sectors cylinders ≅ 𝟭 (CBU.{max v r t} bordisms partitionFunction
    traceFolds) :=
  Resolution.iso (expansion.{t} sectors cylinders) (resolution.{t} sectors cylinders)

theorem identityResolution_unitary (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (identityResolution.{t} sectors cylinders).inv.app X = dagger ((identityResolution.{t} sectors
      cylinders).hom.app X) :=
  resolution_unitary.{t} sectors cylinders X

/-- The evaluation is a natural transformation from the bra-ket composite. -/
def partEvaluation (i : sectors.Index) : partFunctor.{t} sectors cylinders i ⟶ 𝟭 (CBU.{max v r t} bordisms
    partitionFunction traceFolds) where
  app X := evaluation.{t} sectors cylinders i X
  naturality _ _ f := evaluation_natural.{t} sectors cylinders i f

def partInclusion (i : sectors.Index) : partFunctor.{t} sectors cylinders i ⟶ expansionFunctor.{t} sectors
    cylinders :=
  partEvaluation.{t} sectors cylinders i ≫ (identityResolution.{t} sectors cylinders).inv

theorem identityResolution_part (i : sectors.Index) :
    partInclusion.{t} sectors cylinders i ≫ (identityResolution.{t} sectors cylinders).hom =
      partEvaluation.{t} sectors cylinders i := by
  rw [partInclusion, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- These natural transformations have the actual direct sum
inclusions as components. -/
theorem partInclusion_app (i : sectors.Index) (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (partInclusion.{t} sectors cylinders i).app X = sectorInclusion.{t} sectors cylinders X i := by
  change evaluation.{t} sectors cylinders i X ≫ (resolution.{t} sectors cylinders X).inv = _
  rw [← resolution_inclusion.{t} sectors cylinders X i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Wormholes.TracePairingData.CBU
