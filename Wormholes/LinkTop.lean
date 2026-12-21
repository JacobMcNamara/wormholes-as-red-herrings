module

public import Wormholes.LinkEvaluation
public import Wormholes.JoinSpan

/-!
# Bounding the new diagram spaces by spaces of supported arrows

It suffices to bound the original diagrams and the products of
two mixed maps through one common target.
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


theorem top_image_le (i j : κ)
    (s : Submodule ℂ (MatrixMorphismPair (Y j) (Y i) (E' j) (E' i)))
    (hs : diagrams₂.hom i j ≤ s)
    (hm : ∀ k, ∀ a ∈ A.maps k i, ∀ b ∈ A.maps k j,
      (a.1ᴴ * b.1, b.2 ≫ imageDagger partitionFunction traceFolds a.2) ∈ s) :
    (A.diagrams cylinders hi T U).hom (.inr i) (.inr j) ≤
      s.map (GramMatch.coordinates cylinders Y U i j) := by
  apply (A.matrix cylinders hi T U).top_le i j
  · exact Submodule.map_mono hs
  · intro k a ha b hb
    obtain ⟨p,hp,rfl⟩ := (A.matrix_mem_iff cylinders hi T U k i a).mp ha
    obtain ⟨q,hq,rfl⟩ := (A.matrix_mem_iff cylinders hi T U k j b).mp hb
    refine ⟨_,hm k p hp q hq,Prod.ext rfl ?_⟩
    change (U j).decomposition.operator cylinders (U i).decomposition (q.2 ≫ imageDagger partitionFunction
      traceFolds p.2) = _
    rw [(U j).decomposition.operator_comp cylinders (T k).decomposition (U i).decomposition,
      (U i).decomposition.operator_dagger cylinders (T k).decomposition]

end Link
end MorphismDiagrams
end Wormholes.TracePairingData
