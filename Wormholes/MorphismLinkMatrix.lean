module

public import Wormholes.MorphismLink
public import Wormholes.DiagramJoin

/-!
# Passing from a link of supported arrows to matrix diagrams

The comparison uses independent finite resolutions on the two sides.
Every source compatibility condition passes to ordinary matrix products.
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

def coordinates (E : ι → Type u) (E' : κ → Type u) (i : ι) (j : κ) :
    MatrixMorphismPair (Y j) (X i) (E' j) (E i) →ₗ[ℂ]
      Matrix (E i) (E' j) ℂ × Matrix ((T i).decomposition.Ix cylinders)
        ((U j).decomposition.Ix cylinders) ℂ where
  toFun p := (p.1, (U j).decomposition.operator cylinders (T i).decomposition p.2)
  map_add' p q := by simp
  map_smul' c p := by simp

def matrix : (diagrams₁.matrix cylinders hi T).Link (diagrams₂.matrix cylinders hi U) where
  maps i j := (A.maps i j).map (coordinates cylinders T U E E' i j)
  left := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := (diagrams₁.matrix_mem_iff cylinders hi T i j a).mp ha
    obtain ⟨q,hq,rfl⟩ := hb
    refine ⟨_,A.left p q hp hq,Prod.ext rfl ?_⟩
    exact (U k).decomposition.operator_comp cylinders (T j).decomposition (T i).decomposition q.2 p.2
  right := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := (diagrams₂.matrix_mem_iff cylinders hi U j k b).mp hb
    refine ⟨_,A.right p q hp hq,Prod.ext rfl ?_⟩
    exact (U k).decomposition.operator_comp cylinders (U j).decomposition (T i).decomposition q.2 p.2
  reduce := by
    intro i j k a b ha hb
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := hb
    apply (diagrams₁.matrix_mem_iff cylinders hi T i j _).mpr
    refine ⟨_,A.reduce p q hp hq,Prod.ext rfl ?_⟩
    change (T j).decomposition.operator cylinders (T i).decomposition (imageDagger partitionFunction traceFolds
      q.2 ≫ p.2) = _
    rw [(T j).decomposition.operator_comp cylinders (U k).decomposition (T i).decomposition,
      (U k).decomposition.operator_dagger cylinders (T j).decomposition]
    rfl

theorem matrix_mem_iff (i j) (a) :
    a ∈ (A.matrix cylinders hi T U).maps i j ↔
      ∃ p ∈ A.maps i j, (p.1, (U j).decomposition.operator cylinders (T i).decomposition p.2) = a := Iff.rfl

abbrev diagrams := (A.matrix cylinders hi T U).diagrams

theorem diagrams_mem_iff (i j) (a) :
    a ∈ (A.diagrams cylinders hi T U).hom (.inl i) (.inr j) ↔
      ∃ p ∈ A.maps i j, (p.1, (U j).decomposition.operator cylinders (T i).decomposition p.2) = a := by
  rw [diagrams, MatrixDiagrams.Link.maps_eq]
  exact A.matrix_mem_iff cylinders hi T U i j a

end Link
end MorphismDiagrams
end Wormholes.TracePairingData
