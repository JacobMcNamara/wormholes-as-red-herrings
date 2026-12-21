module

public import Wormholes.MorphismLinkMatrix
public import Wormholes.MorphismEvaluation

/-!
# Transfer of a family of rectangular arrows in the combined system

The transfer on the original diagrams is unchanged. The rectangular
transfer is characterized by the supported-arrow tests on the link.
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

theorem transfer_original (i j : ι) (m : Matrix ((T i).decomposition.Ix cylinders)
    ((T j).decomposition.Ix cylinders) ℂ) :
    (A.diagrams cylinders hi T U).transfer (.inl i) (.inl j) m =
      (diagrams₁.matrix cylinders hi T).transfer i j m := by
  let d := (A.diagrams cylinders hi T U).restrict Sum.inl
  exact ((A.diagrams cylinders hi T U).transfer_restrict (fun k : ι => Sum.inl k) i j m).symm.trans
    (d.transfer_eq_of_hom i j (diagrams₁.matrix cylinders hi T) ((A.matrix cylinders hi T U).base_eq i j) m)

theorem transfer_of_evaluates (i j) (f : Y j ⟶ X i) (m : Matrix (E i) (E' j) ℂ)
    (he : MatrixMorphismPair.Evaluates (y j) (A.maps i j) f m) :
    (A.diagrams cylinders hi T U).transfer (.inl i) (.inr j)
      ((U j).decomposition.operator cylinders (T i).decomposition f) = m := by
  apply (A.diagrams cylinders hi T U).transfer_unique_pairing
  · obtain ⟨g,hg⟩ := he.1
    exact ⟨(U j).decomposition.operator cylinders (T i).decomposition g,
      (A.diagrams_mem_iff cylinders hi T U i j _).mpr ⟨(m,g),hg,rfl⟩⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := (A.diagrams_mem_iff cylinders hi T U i j p).mp hp
    exact (he.2 a ha).trans ((U j).operator_pairing cylinders hi (y j) (x i) (T i).decomposition a.2 f).symm

end Link
end MorphismDiagrams
end Wormholes.TracePairingData
