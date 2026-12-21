module

public import Wormholes.BUYonedaFull
public import Wormholes.BUSectorClassification

/-!
# Equality of all overlaps up to unitary isomorphism

Pointwise tests suffice to detect the existence of a unitary. Recovering
the particular unitary, as in §7.4, uses the naturality of the family.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

/-- The exact correspondence of unitaries, including the naturality
requirement for a specified family of overlap isomorphisms. -/
def unitaryIsoEquiv (Y Y' : CBU.{w} bordisms partitionFunction traceFolds) :
    { e : Y ≅ Y' // e.inv = dagger e.hom } ≃
      { e : against sectors cylinders Y ≅ against sectors cylinders Y' // ∀ X, IsUnitary (e.hom.app X) } :=
  (pairing sectors cylinders).unitaryIsoEquiv (fullyFaithful sectors cylinders) Y Y'

/-- The pointwise criterion needs no compatibility among its witnesses. -/
theorem unitary_iff_overlap (Y Y' : CBU.{w} bordisms partitionFunction traceFolds) :
    (∃ e : Y ≅ Y', e.inv = dagger e.hom) ↔
      ∀ X, Nonempty (Overlap sectors cylinders X Y ≃ₗᵢ[ℂ] Overlap sectors cylinders X Y') := by
  constructor
  · rintro ⟨e,he⟩ X
    exact ⟨(pairing sectors cylinders).testUnitary (e := e) he X⟩
  · intro h
    apply (unitary_iff_multiplicities sectors cylinders Y Y').mpr
    intro i
    obtain ⟨f⟩ := h (sector sectors i)
    exact ⟨((simple sectors cylinders i Y).trans f).trans (simple sectors cylinders i Y').symm⟩

end Overlap
end Wormholes.TracePairingData.CBU
