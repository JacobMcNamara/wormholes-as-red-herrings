module

public import Wormholes.LinkTop
public import Wormholes.MorphismJoin

/-!
# An exact criterion for the new spaces in a join

If every product through an original object already belongs to the
second system, joining preserves its spaces exactly.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

open Matrix


universe u

namespace MorphismDiagrams

variable {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
  ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} {E' : κ → Type u} [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (diagrams₂ : MorphismDiagrams Y E' y)

namespace Link

variable {diagrams₁ diagrams₂} (A : diagrams₁.Link diagrams₂) {sectors : SectorRepresentatives bordisms
  partitionFunction traceFolds}
  (cylinders : bordisms.CylinderSemigroup) (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i)) (U : ∀ j, sectors.Resolution (Y j))


set_option maxHeartbeats 1200000 in
theorem join_top_eq (i j : κ)
    (hm : ∀ k, ∀ a ∈ A.maps k i, ∀ b ∈ A.maps k j,
      (a.1ᴴ * b.1, b.2 ≫ imageDagger partitionFunction traceFolds a.2) ∈ diagrams₂.hom i j) :
    (A.join cylinders hi T U).hom (.inr i) (.inr j) = diagrams₂.hom i j := by
  refine le_antisymm ?_ (A.join_top_le cylinders hi T U i j)
  intro p hp
  change (p.1, (U j).decomposition.operator cylinders (U i).decomposition p.2) ∈
    (A.diagrams cylinders hi T U).hom (.inr i) (.inr j) at hp
  have he := A.top_image_le cylinders hi T U i j (diagrams₂.hom i j) le_rfl hm hp
  obtain ⟨q,hq,h⟩ := he
  have eq : q = p := GramMatch.coordinates_injective (E := E') cylinders Y U i j h
  exact eq ▸ hq

end Link
end MorphismDiagrams
end Wormholes.TracePairingData
