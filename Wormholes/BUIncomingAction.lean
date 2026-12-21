module

public import Wormholes.BUHSToSector
public import Wormholes.BUOverlapAction

/-!
# Precomposition on ⟨⟨A|μ⟩⟩

Under the identification with Hilbert–Schmidt morphisms satisfying
Pz = z, precomposition by t : B → A is the right action of t in the
regular representation. This holds for any Hilbert–Schmidt t.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i j : sectors.Index} {A B C : Obj}

theorem hsProjector_post_regular {X : ProjectorImage bordisms partitionFunction traceFolds} (w : X.HSProjector)
    (a : X ⟶ identityProjector partitionFunction traceFolds A) (t : bordisms.HSHom partitionFunction A B) :
    w.outKet (a ≫ regularArrow partitionFunction traceFolds t) = compose partitionFunction traceFolds X.obj
      A B t (w.outKet a) := rfl

theorem toHSToSector_pre (t : bordisms.HSHom partitionFunction B A) (y : HomToSector.{w} sectors cylinders i A) :
    (toHSToSector sectors cylinders i B (incomingMap (sector_simple sectors cylinders i)
      (imageEmbedding.{w}.map (regularArrow partitionFunction traceFolds t)) y)).val =
        compose partitionFunction traceFolds _ _ _ (toHSToSector sectors cylinders i A y).val t := by
  erw [toHSToSector_compressToSectorDagger.{w} sectors cylinders i B, compressToSectorDagger_incomingMap
    sectors cylinders (regularArrow partitionFunction traceFolds t) y,
    ← regularArrow_dagger, toHSToSector_compressToSectorDagger sectors cylinders i A y]
  erw [hsProjector_post_regular, dagger_compose, bordisms.dagger_invol, map_smul, smul_apply]
  rfl

end Wormholes.TracePairingData.CBU
