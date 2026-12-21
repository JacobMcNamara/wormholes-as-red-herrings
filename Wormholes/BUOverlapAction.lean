module

public import Wormholes.BUOverlap
public import Wormholes.BUBridgeAction

/-!
# Naturality of the identification in (7.58)

For x ∶ μ → B and y ∶ A → μ the map sends x ⊗ y to |x ∘ y⟩ / √d_μ.
Postcomposition acts on x, precomposition on y. In the formula
using y†, precomposition by T becomes postcomposition by T†.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i : sectors.Index} {A B C : Obj}

theorem compressFromSector_sectorMap (T : identityProjector partitionFunction traceFolds B ⟶
    identityProjector partitionFunction traceFolds C)
    (x : HomFromSector.{w} sectors cylinders i B) :
    compressFromSector sectors cylinders (i := i) (A := C) (sectorMap sectors cylinders i
      (imageEmbedding.{w}.map T) x) =
      compressFromSector sectors cylinders x ≫ T := by
  apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).map_injective
  rw [Functor.map_comp, imageEmbedding_compressFromSector sectors cylinders x]
  exact imageEmbedding_compressFromSector.{w} sectors cylinders (i := i) (A := C) (x ≫ imageEmbedding.map T)

theorem compressToSectorDagger_incomingMap (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (y : HomToSector.{w} sectors cylinders i A) :
    compressToSectorDagger sectors cylinders (i := i) (A := C)
      (incomingMap (sector_simple sectors cylinders i) (imageEmbedding.{w}.map T) y) =
      compressToSectorDagger sectors cylinders y ≫ imageDagger partitionFunction traceFolds T := by
  refine Eq.trans (congrArg (compressFromSector.{w} sectors cylinders (i := i) (A := C)) ?_)
    (compressFromSector_sectorMap.{w} sectors cylinders (i := i) (imageDagger partitionFunction traceFolds T)
      (dagger y))
  exact (dagger_comp (imageEmbedding.{w}.map T) y).trans
    (congrArg (dagger y ≫ ·) (imageEmbedding_dagger.{w} T).symm)

/-- Left multiplication acts on the outgoing multiplicity space. -/
theorem pairHalfERBridges_left (T : identityProjector partitionFunction traceFolds B ⟶
    identityProjector partitionFunction traceFolds C)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A) :
    T.val A (pairHalfERBridges sectors cylinders A B i x y) =
      pairHalfERBridges sectors cylinders A C i (sectorMap sectors cylinders i (imageEmbedding.{w}.map T)
        x) y := by
  unfold pairHalfERBridges normalizedBridge
  rw [compressFromSector_sectorMap sectors cylinders T x]
  refine ((T.val A).map_smul _ _).trans ?_
  exact congrArg (_ • ·) (bridge_left sectors cylinders T (compressFromSector sectors cylinders x)
    (compressToSectorDagger sectors cylinders y))

/-- Right multiplication acts by precomposition on the incoming multiplicity space. -/
theorem pairHalfERBridges_right (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A) :
    overlapRight T B (pairHalfERBridges sectors cylinders A B i x y) =
      pairHalfERBridges sectors cylinders C B i x
        (incomingMap (sector_simple sectors cylinders i) (imageEmbedding.{w}.map T) y) := by
  unfold pairHalfERBridges normalizedBridge
  rw [map_smul, bridge_right, compressToSectorDagger_incomingMap]

end Wormholes.TracePairingData.CBU
