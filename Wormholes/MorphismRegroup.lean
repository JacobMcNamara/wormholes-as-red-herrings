module

public import Wormholes.MorphismSum

/-!
# Grouping a sum of labels by its two summands

This keeps all four spaces of arrows unchanged, and makes the
families of objects explicit on each summand.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical
namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {J : Type*} {X : J → ProjectorImage bordisms partitionFunction traceFolds} {E : J → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector} (diagrams₁ : MorphismDiagrams X E x)

variable (Y : J → ProjectorImage bordisms partitionFunction traceFolds) (y : ∀ i, (Y i).HSProjector)
  (h : ∀ i, X i = Y i)

def relabelHom (i j : J) :
    Submodule ℂ (MatrixMorphismPair (Y j) (Y i) (E j) (E i)) :=
  (h i) ▸ (h j) ▸ diagrams₁.hom i j

def relabel (hx : ∀ i, ((h i) ▸ x i : (Y i).HSProjector) = y i) : MorphismDiagrams Y E y := by
  refine ⟨diagrams₁.relabelHom Y h, ?_, ?_, ?_, ?_⟩
  all_goals
    have he := funext h
    subst Y
    have hf : x = y := by
      funext i
      exact hx i
    subst y
  · exact diagrams₁.identity
  · intro i j
    exact diagrams₁.dagger (i := i) (j := j)
  · intro i j k
    exact diagrams₁.comp (i := i) (j := j) (k := k)
  · exact diagrams₁.gram

variable {ι κ : Type*} {U : ι ⊕ κ → ProjectorImage bordisms partitionFunction traceFolds} {B : ι ⊕ κ → Type*}
  [∀ i, Fintype (B i)] {u : ∀ i, (U i).HSProjector} (diagrams₂ : MorphismDiagrams U B u)

abbrev regroupObj (U : ι ⊕ κ → ProjectorImage bordisms partitionFunction traceFolds) :=
  sumObj (fun i => U (.inl i)) (fun i => U (.inr i))

def regroup : MorphismDiagrams (regroupObj U) B
    (sumHSProjector (fun i => u (.inl i)) (fun i => u (.inr i))) :=
  diagrams₂.relabel _ _ (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)

end Wormholes.TracePairingData.MorphismDiagrams
