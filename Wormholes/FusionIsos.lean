module

public import Wormholes.ProjectorImageIsos
public import Wormholes.FusionParity

/-!
# Fusion of μ-sectors (8.11)–(8.12)

Fix representatives for the simple objects. Decompose μ ⊔ ν as a
finite orthogonal direct sum of such representatives. For a summand
p of type ρ, the inclusion iₚ ∶ ρ → μ ⊔ ν is a basis vector of
the fusion Hilbert space 𝒱_{μν}^ρ. For fixed ρ the number of these
summands is the fusion coefficient N_{μν}^ρ.

We use the symmetry, associator and unitors induced by disjoint
union of the manifolds carrying the chosen minimal projectors.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Choose a decomposition of μ ⊔ ν into simple objects as in (8.12). -/
abbrev resolution (i j : sectors.Index) := sectors.fusion cylinders
    symmetricLaws.ketBoundaryIsos.partialComposition symmetricLaws.coherent.gluing i j

/-- A summand p of μ ⊔ ν. The index includes its sector ρ and
the choice of one copy of ρ. -/
abbrev FusionBasisIndex (i j : sectors.Index) := ↥(symmetricLaws.resolution sectors i j).pieces

/-- The sector ρ of summand p in the fusion of μ and ν. -/
abbrev outputSector (i j : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i j) :=
    (symmetricLaws.resolution sectors i j).label p

abbrev pairObj (i j : sectors.Index) := symmetricLaws.prod (sectors.rep i) (sectors.rep j)

def swapSector (i j : sectors.Index) : symmetricLaws.pairObj sectors i j ≅ symmetricLaws.pairObj sectors j i :=
  symmetricLaws.swapIso ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    ((sectors.rep j).hsProjector cylinders (sectors.minimal j))

def assocSector (i j k : sectors.Index) :
    symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k) ≅ symmetricLaws.prod (sectors.rep i)
      (symmetricLaws.pairObj sectors j k) :=
  symmetricLaws.assocIso ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    ((sectors.rep j).hsProjector cylinders (sectors.minimal j))
    ((sectors.rep k).hsProjector cylinders (sectors.minimal k))

theorem swapSector_unitary (i j : sectors.Index) :
    (symmetricLaws.swapSector sectors i j).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.swapSector sectors i j).hom := rfl

theorem assocSector_unitary (i j k : sectors.Index) :
    (symmetricLaws.assocSector sectors i j k).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.assocSector sectors i j k).hom := rfl

variable (unitorLaws : boundaryOps.UnitorLaws)

def unitLSector (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) :
    sectors.rep i ≅ symmetricLaws.pairObj sectors (sectors.unitIndex spatial) i :=
  symmetricLaws.unitLIso ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) unitorLaws ≪≫
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (sectors.unitIso spatial).symm (Iso.refl (sectors.rep i))

theorem unitLSector_unitary (i : sectors.Index) :
    (symmetricLaws.unitLSector sectors unitorLaws i).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.unitLSector sectors unitorLaws i).hom := by
  have hu : (sectors.unitIso spatial).symm.inv = imageDagger partitionFunction traceFolds (sectors.unitIso
    spatial).symm.hom := by
    change (sectors.unitIso spatial).hom = imageDagger partitionFunction traceFolds (sectors.unitIso spatial).inv
    rw [sectors.unitIso_inv, imageDagger_invol]
  have hi : (Iso.refl (sectors.rep i)).inv = imageDagger partitionFunction traceFolds (Iso.refl
    (sectors.rep i)).hom :=
    (imageDagger_id _ _ _).symm
  simp only [unitLSector, Iso.trans_inv, Iso.trans_hom, imageDagger_comp]
  rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _ hu hi, symmetricLaws.unitLIso_unitary]

def unitRSector (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) :
    sectors.rep i ≅ symmetricLaws.pairObj sectors i (sectors.unitIndex spatial) :=
  symmetricLaws.unitRIso ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) unitorLaws ≪≫
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (Iso.refl (sectors.rep i)) (sectors.unitIso spatial).symm

theorem unitRSector_unitary (i : sectors.Index) :
    (symmetricLaws.unitRSector sectors unitorLaws i).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.unitRSector sectors unitorLaws i).hom := by
  have hu : (sectors.unitIso spatial).symm.inv = imageDagger partitionFunction traceFolds (sectors.unitIso
    spatial).symm.hom := by
    change (sectors.unitIso spatial).hom = imageDagger partitionFunction traceFolds (sectors.unitIso spatial).inv
    rw [sectors.unitIso_inv, imageDagger_invol]
  have hi : (Iso.refl (sectors.rep i)).inv = imageDagger partitionFunction traceFolds (Iso.refl
    (sectors.rep i)).hom :=
    (imageDagger_id _ _ _).symm
  simp only [unitRSector, Iso.trans_inv, Iso.trans_hom, imageDagger_comp]
  rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _ hi hu, symmetricLaws.unitRIso_unitary]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
