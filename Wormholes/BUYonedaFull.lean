module

public import WStar.HilbertYoneda
public import Wormholes.BUCompletion
public import Wormholes.BUBlockDecomposition
public import Wormholes.BUYonedaTransform

/-!
# Full faithfulness of W*-Yoneda on the completed category

For any natural transformation restrict to the simple test objects.
The uniform bound needed for the block lift follows from countable sums.
There is no additional boundedness hypothesis on the transformation.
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

set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 60000

theorem transform_injective :
    Function.Injective (transform sectors cylinders (Y := Y) (Y' := Y')) := by
  intro f g h
  apply sectorMap_ext sectors cylinders
  intro i
  rw [← extract_transform, ← extract_transform sectors cylinders g, h]

theorem transform_surjective :
    Function.Surjective (transform sectors cylinders (Y := Y) (Y' := Y')) := by
  intro τ
  obtain ⟨M,hm,hM⟩ := (pairing sectors cylinders).component_bound isCauchyComplete τ
  have hb (i : sectors.Index) : ‖extract sectors cylinders τ i‖ ≤ M :=
    (extract_bound sectors cylinders τ i).trans (hM (sector sectors i))
  obtain ⟨f,hf,_⟩ := exists_unique_of_blocks sectors cylinders (extract sectors cylinders τ) hm hb
  exact ⟨f,transform_eq_of_extract sectors cylinders τ hf⟩

/-- Transformations of overlap functors are exactly arrows in CBU. -/
def homEquiv (Y Y' : CBU.{w} bordisms partitionFunction traceFolds) : (Y ⟶ Y') ≃ (against sectors cylinders Y ⟶
    against sectors cylinders Y') :=
  Equiv.ofBijective (transform sectors cylinders) ⟨transform_injective sectors cylinders,
    transform_surjective sectors cylinders⟩

/-- W*-categorical Yoneda for the atomic completed category. -/
def fullyFaithful : (yoneda.{w} sectors cylinders).FullyFaithful where
  preimage {Y Y'} := (homEquiv sectors cylinders Y Y').symm
  map_preimage {Y Y'} := (homEquiv sectors cylinders Y Y').apply_symm_apply
  preimage_map {Y Y'} := (homEquiv sectors cylinders Y Y').symm_apply_apply

end Overlap
end Wormholes.TracePairingData.CBU
