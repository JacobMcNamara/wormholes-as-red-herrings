module

public import Wormholes.BUBridgeDensity

/-!
# Composition through the Hartle–Hawking object

Choose a representative of the ∅-sector and a unitary isomorphism
to ∅. Composing this isomorphism with its dagger gives the identity,
represented by |∅⟩. The Gram identity then gives norm one for the
representative ket. Thus the map from this summand is just composition
through ∅.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B : Obj}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData)

theorem regularArrow_emptyKet (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) (spatial : bordisms.SpatialData) :
    regularArrow partitionFunction traceFolds (spatial.emptyKet partitionFunction) =
      𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  exact spatial.unit_left partitionFunction traceFolds

/-- The two occurrences of `unitIso` give |∅⟩ ∈ Hom^HS(∅,∅). -/
theorem bridge_emptyKet :
    bridge sectors cylinders (sectors.unitIso spatial).hom (sectors.unitIso spatial).hom =
      spatial.emptyKet partitionFunction := by
  apply regularArrow_injective partitionFunction traceFolds cylinders
  rw [regularArrow_emptyKet]
  exact (Subtype.ext (bridge_regular sectors cylinders (sectors.unitIso spatial).hom (sectors.unitIso
    spatial).hom) :
    regularArrow partitionFunction traceFolds (bridge sectors cylinders (sectors.unitIso spatial).hom
      (sectors.unitIso spatial).hom) =
      imageDagger partitionFunction traceFolds (sectors.unitIso spatial).hom ≫
        (sectors.unitIso spatial).hom).trans
    (by rw [← sectors.unitIso_inv, Iso.inv_hom_id])

/-- No scale factor is needed in the ∅-sector. -/
theorem unitSectorBridge_norm : ‖(repHSProjector cylinders sectors (sectors.unitIndex spatial)).ket‖ = 1 := by
  have h := bridge_gram sectors cylinders (sectors.unitIso spatial).hom (sectors.unitIso spatial).hom
    (sectors.unitIso spatial).hom (sectors.unitIso spatial).hom
  rw [bridge_emptyKet, ← sectors.unitIso_inv, Iso.hom_inv_id, sectors.scalar_id, one_mul, one_mul] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    spatial.emptyKet_norm, Complex.ofReal_pow]

/-- The map for the ∅-sector is composition through ∅. -/
theorem unitSectorBridge_compose (x : bordisms.HSHom partitionFunction spatial.empty B)
    (y : bordisms.HSHom partitionFunction A spatial.empty) :
    normalizedBridge sectors cylinders ((sectors.unitIso spatial).hom ≫ regularArrow partitionFunction
      traceFolds x)
      ((sectors.unitIso spatial).hom ≫ imageDagger partitionFunction traceFolds (regularArrow partitionFunction
        traceFolds y)) =
      compose partitionFunction traceFolds A spatial.empty B x y := by
  apply regularArrow_injective partitionFunction traceFolds cylinders
  rw [normalizedBridge_regularArrow, unitSectorBridge_norm, Complex.ofReal_one, inv_one, one_smul,
    imageDagger_comp, imageDagger_invol, ← sectors.unitIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, regularArrow_comp]

end Wormholes.TracePairingData.CBU
