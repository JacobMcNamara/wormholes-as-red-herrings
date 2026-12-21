module

public import Wormholes.TannakaEquivalence
public import SuperHilbert.UnitaryRepSchur
public import Wormholes.BUSector
public import WStar.CauchyEquivalence

/-!
# Sectors correspond exactly to irreducible unitary representations
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction) {A B C V : Obj}

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

open CategoryTheory TauCeti SuperHilbert
open scoped CBU CBUvN

variable {𝒵} (E : 𝒵.symmetryExtension)

include E in
/-- Every continuous unitary representation may be split and summed
within the representation category at this Hilbert universe. -/
theorem repCauchy : WStar.IsCauchyComplete.{h} (UnitaryRep.{h} 𝒵.Aut) :=
  CBU.isCauchyComplete.of_unitary_equivalence (repEquivalence E) (repCounit_unitary E)

/-- The scalar criterion transfers through any fully faithful linear
functor, here applied to the canonical lift. -/
theorem sector_iff_irreducible (V : CBU.{h} bordisms partitionFunction identities.traceFolds) :
    V.IsSector ↔ ((liftToRep E).obj V).Irreducible := by
  rw [UnitaryRep.irreducible_iff_scalar]
  let L := liftToRep E
  change V.IsSector ↔ (𝟙 (L.obj V) : L.obj V ⟶ L.obj V) ≠ 0 ∧
    ∀ f : L.obj V ⟶ L.obj V, ∃ c : ℂ, f = c • 𝟙 (L.obj V)
  constructor
  · rintro ⟨hne,hs⟩
    refine ⟨fun h => hne (L.map_injective (by rw [L.map_id, L.map_zero, h])), fun f => ?_⟩
    obtain ⟨g,rfl⟩ := L.map_surjective f
    obtain ⟨c,rfl⟩ := hs g
    exact ⟨c,by rw [L.map_smul, L.map_id]⟩
  · rintro ⟨hne,hs⟩
    refine ⟨fun h => hne (by rw [← L.map_id, h, L.map_zero]), fun f => ?_⟩
    obtain ⟨c,hc⟩ := hs (L.map f)
    exact ⟨c,L.map_injective (by rw [L.map_smul, L.map_id, hc])⟩

end Wormholes.TracePairingData.Realization
