module

public import Wormholes.BUSectorEquiv
public import Wormholes.BUSectorOperators
public import Wormholes.FiberMap

/-!
# Naturality of the identification of ℋ_A^μ with the space zP = z

The normalized identification intertwines postcomposition in 𝒞_BU
with the action in the regular representation. It is natural for
all morphisms in the double commutant.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index) {A B : Obj}

theorem sectorEquiv_natural
    (f : identityProjector partitionFunction traceFolds A ⟶ identityProjector partitionFunction traceFolds B)
    (x : ofProjector.{w} (sectors.rep i) ⟶ ofProjector (identityProjector partitionFunction traceFolds A)) :
    sectorEquiv sectors cylinders i B (x ≫ imageEmbedding.map f) =
      sectors.hsSectorMap cylinders i f.val f.property.1 (sectorEquiv sectors cylinders i A x) := by
  have hc : imageCompress (x ≫ imageEmbedding.map f) = imageCompress x ≫ f := by
    apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp]
    exact (imageMap_compress _).trans
      (congrArg (· ≫ imageEmbedding.map f) (imageMap_compress x)).symm
  exact (congrArg (normalizedSectorMap sectors cylinders i B) hc).trans
    (normalizedSectorMap_natural sectors cylinders (imageCompress x) f)

def forgetBlock {μ : CBU.{w} bordisms partitionFunction traceFolds} (h : IsSector μ)
    (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (multiplicity h X).space ≃ₗᵢ[ℂ] (μ ⟶ X) :=
  LinearIsometryEquiv.refl ℂ (μ ⟶ X)

/-- Apply the same identification along an equal embedding functor. -/
def sectorEquivOfEmbedding (T : CBUvN bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms
    partitionFunction traceFolds)
    (h : intoIdempotentCompletion partitionFunction traceFolds ⋙ imageEmbedding = T) (A : Obj) :
    sectorHilbert sectors cylinders i (T.obj ⟨A⟩) ≃ₗᵢ[ℂ] sectors.HSFromSector cylinders i A := by
  subst T
  exact (forgetBlock (μ := ofProjector.{w} (sectors.rep i))
    (sector_simple.{w} sectors cylinders i) (ofProjector.{w} (identityProjector partitionFunction traceFolds
      A))).trans
      (sectorEquiv.{w} sectors cylinders i A)

private theorem manifoldSectorEquiv_transport (T : CBUvN bordisms partitionFunction traceFolds ⥤ CBU.{w}
    bordisms partitionFunction traceFolds)
    (h : intoIdempotentCompletion partitionFunction traceFolds ⋙ imageEmbedding = T)
    (f : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩)
    (x : sectorHilbert sectors cylinders i (T.obj ⟨A⟩)) :
    sectorEquivOfEmbedding sectors cylinders i T h B (sectorMap sectors cylinders i (T.map f) x) =
      sectors.hsSectorMap cylinders i (A := A) (B := B) f.val f.property (sectorEquivOfEmbedding sectors
        cylinders i T h A x) := by
  subst T
  exact sectorEquiv_natural sectors cylinders i (A := A) (B := B) ((intoIdempotentCompletion partitionFunction
    traceFolds).map f) x

/-- The boundary is included through its identity projection. -/
abbrev manifoldSectorEquiv (A : Obj) :
    sectorHilbert sectors cylinders i (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds))
      ≃ₗᵢ[ℂ] sectors.HSFromSector cylinders i A :=
  sectorEquivOfEmbedding sectors cylinders i embedding.{w} intoIdempotentCompletion_comp A

set_option maxHeartbeats 45000 in
/-- Postcomposition in 𝒞_BU acts on zP = z by the corresponding morphism
in the double commutant. -/
theorem manifoldSectorEquiv_natural (f : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩)
    (x : sectorHilbert sectors cylinders i (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction
      traceFolds))) :
    manifoldSectorEquiv.{w} sectors cylinders i B (sectorMap sectors cylinders i (embedding.{w}.map f) x) =
      sectors.hsSectorMap cylinders i (A := A) (B := B) f.val f.property (manifoldSectorEquiv.{w} sectors
        cylinders i A x) := by
  have h := manifoldSectorEquiv_transport.{w} sectors cylinders i (A := A) (B := B)
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (intoIdempotentCompletion_comp.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)) f x
  with_reducible exact h

end Wormholes.TracePairingData.CBU
