module

public import Wormholes.SectorDecompositionMatrices

/-!
# Matrix coordinates for unitary identifications of projection objects

The decompositions may index their summands by different finite sets. Transporting an
endomorphism between two copies uses the adjoint of the identification
on the domain side.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {X Y Y' : ProjectorImage bordisms partitionFunction traceFolds}
  (T : sectors.SectorDecomposition X) (cylinders : bordisms.CylinderSemigroup)
    (V : sectors.SectorDecomposition Y) (V' : sectors.SectorDecomposition Y')

theorem operator_unitary (e : X ≅ Y) (he : e.inv = imageDagger partitionFunction traceFolds e.hom) :
    (T.operator cylinders V e.hom)ᴴ * T.operator cylinders V e.hom = 1 ∧
      T.operator cylinders V e.hom * (T.operator cylinders V e.hom)ᴴ = 1 := by
  rw [← T.operator_dagger, ← he, ← T.operator_comp cylinders V T, ← V.operator_comp cylinders T V,
    Iso.hom_inv_id, Iso.inv_hom_id, T.operator_id, V.operator_id]
  exact ⟨rfl,rfl⟩

theorem operator_transport (e : X ≅ Y) (e' : X ≅ Y')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) (f : X ⟶ X) :
    T.operator cylinders V' e'.hom * T.operator cylinders T f * (T.operator cylinders V e.hom)ᴴ =
      V.operator cylinders V' (e.inv ≫ f ≫ e'.hom) := by
  rw [← T.operator_dagger, ← he, ← T.operator_comp cylinders T V', ← V.operator_comp cylinders T V']

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
