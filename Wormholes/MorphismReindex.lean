module

public import Wormholes.MorphismDiagrams

/-!
# Reindexing arrow diagrams

A label map may repeat or discard objects. Independent equivalences of
their finite matrix coordinates then pull the hom spaces back, keeping
the supported arrows unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (f : κ → ι)
  {E' : κ → Type*} [∀ j, Fintype (E' j)] (e : ∀ j, E (f j) ≃ E' j)

/-- Write the matrix in the original coordinates, keeping the morphism fixed. -/
def reindexBack (i j : κ) :
    MatrixMorphismPair (X (f j)) (X (f i)) (E' j) (E' i) →ₗ[ℂ]
      MatrixMorphismPair (X (f j)) (X (f i)) (E (f j)) (E (f i)) where
  toFun a := (a.1.submatrix (e i) (e j), a.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Change the indexing of objects and the matrix coordinates at each label.
The label map is arbitrary; in particular it need not be injective. -/
def reindex : MorphismDiagrams (fun j => X (f j)) E' (fun j => x (f j)) where
  hom i j := (diagrams.hom (f i) (f j)).comap (reindexBack f e i j)
  identity i := by
    change ((1 : Matrix (E' i) (E' i) ℂ).submatrix (e i) (e i), 𝟙 (X (f i))) ∈
      diagrams.hom (f i) (f i)
    have hone : (1 : Matrix (E' i) (E' i) ℂ).submatrix (e i) (e i) =
        (1 : Matrix (E (f i)) (E (f i)) ℂ) := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rw [hone]
    exact diagrams.identity (f i)
  dagger := by
    intro i j a ha
    change (a.1ᴴ.submatrix (e j) (e i), imageDagger partitionFunction traceFolds a.2) ∈ diagrams.hom (f j) (f i)
    rw [← Matrix.conjTranspose_submatrix]
    exact diagrams.dagger (reindexBack f e i j a) ha
  comp := by
    intro i j k a b ha hb
    change ((a.1 * b.1).submatrix (e i) (e k), b.2 ≫ a.2) ∈ diagrams.hom (f i) (f k)
    rw [← Matrix.submatrix_mul_equiv a.1 b.1 (e i) (e j) (e k)]
    exact diagrams.comp (reindexBack f e i j a) (reindexBack f e j k b) ha hb
  gram := by
    intro i j a ha b hb
    have he := diagrams.gram (f i) (f j) (reindexBack f e i j a) ha
      (reindexBack f e i j b) hb
    change ((a.1.submatrix (e i) (e j))ᴴ * b.1.submatrix (e i) (e j)).trace =
      inner ℂ ((x (f j)).outKet a.2) ((x (f j)).outKet b.2) at he
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] at he
    have ht : ((a.1ᴴ * b.1).submatrix (e j) (e j)).trace = (a.1ᴴ * b.1).trace :=
      (e j).sum_comp (fun k => (a.1ᴴ * b.1) k k)
    exact ht.symm.trans he

/-- Test membership using the same morphism and the matrix in the original coordinates. -/
theorem reindex_mem_iff (i j : κ)
    (a : MatrixMorphismPair (X (f j)) (X (f i)) (E' j) (E' i)) :
    a ∈ (diagrams.reindex f e).hom i j ↔
      (a.1.submatrix (e i) (e j), a.2) ∈ diagrams.hom (f i) (f j) := by
  rfl

end Wormholes.TracePairingData.MorphismDiagrams
