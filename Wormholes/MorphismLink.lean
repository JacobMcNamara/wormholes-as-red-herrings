module

public import Wormholes.MorphismDiagrams
public import Wormholes.KetAdjoints

/-!
# Connecting families of supported arrows

A subspace of maps from the second family to the first is closed under
the two diagram actions. Composing a map with a reversed one gives a
diagram on the first family. This implies the Gram law on the subspace.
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

structure Link where
  maps : ∀ i j, Submodule ℂ (MatrixMorphismPair (Y j) (X i) (E' j) (E i))
  left : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
    (b : MatrixMorphismPair (Y k) (X j) (E' k) (E j)),
    a ∈ diagrams₁.hom i j → b ∈ maps j k → (a.1 * b.1,b.2 ≫ a.2) ∈ maps i k
  right : ∀ {i j k} (a : MatrixMorphismPair (Y j) (X i) (E' j) (E i))
    (b : MatrixMorphismPair (Y k) (Y j) (E' k) (E' j)),
    a ∈ maps i j → b ∈ diagrams₂.hom j k → (a.1 * b.1,b.2 ≫ a.2) ∈ maps i k
  reduce : ∀ {i j k} (a : MatrixMorphismPair (Y k) (X i) (E' k) (E i))
    (b : MatrixMorphismPair (Y k) (X j) (E' k) (E j)),
    a ∈ maps i k → b ∈ maps j k →
      (a.1 * b.1ᴴ,imageDagger partitionFunction traceFolds b.2 ≫ a.2) ∈ diagrams₁.hom i j

namespace Link

variable {diagrams₁ diagrams₂} (A : diagrams₁.Link diagrams₂)

theorem gram (cylinders : bordisms.CylinderSemigroup) (i j) :
    GramMatch (y j) (Y := X i) (I := E' j) (J := E i) (A.maps i j : Set _) := by
  intro a ha b hb
  have h := diagrams₁.gram i i _ (diagrams₁.identity i) _ (A.reduce b a hb ha)
  change ((1 : Matrix (E i) (E i) ℂ)ᴴ * (b.1 * a.1ᴴ)).trace =
    inner ℂ ((x i).outKet (𝟙 _)) ((x i).outKet (imageDagger partitionFunction traceFolds a.2 ≫ b.2)) at h
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_mul_comm] at h
  have he := (y j).outKet_inner_precomp cylinders (x i) (x i) (imageDagger partitionFunction traceFolds a.2)
    b.2 (𝟙 (X i))
  rw [imageDagger_invol, Category.comp_id] at he
  rw [h, ← inner_conj_symm, he, inner_conj_symm]

end Link
end MorphismDiagrams
end Wormholes.TracePairingData
