module

public import Wormholes.MorphismEvaluation

/-!
# Reindexing the output of a projected transfer

Only a membership equivalence between the paired spaces is required.
The operators being projected need not lie in either space.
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

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} {I J : Type*} [Fintype I] [Fintype J]

variable {K : Type*} [Fintype K] {x : X.HSProjector}
  {s : Submodule ℂ (MatrixMorphismPair X Y I J)} {s' : Submodule ℂ (MatrixMorphismPair X Y I K)}

theorem MatrixMorphismPair.Evaluates.rows {f : X ⟶ Y} {m : Matrix J I ℂ}
    (he : MatrixMorphismPair.Evaluates x s f m) (e : K ≃ J)
    (hs : ∀ p : MatrixMorphismPair X Y I K, p ∈ s' ↔ (p.1.submatrix e.symm id, p.2) ∈ s) :
    MatrixMorphismPair.Evaluates x s' f (m.submatrix e id) := by
  constructor
  · obtain ⟨g,hg⟩ := he.1
    refine ⟨g, (hs _).mpr ?_⟩
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp,
      Matrix.submatrix_id_id] using hg
  · intro p hp
    have h := he.2 _ ((hs p).mp hp)
    refine Eq.trans ?_ h
    have hm : (m.submatrix e id).submatrix e.symm id = m := by
      ext a b
      simp
    change _ = ((p.1.submatrix e.symm id)ᴴ * m).trace
    conv_rhs => rw [← hm, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]

theorem rows_vector (e : K ≃ J) (m : Matrix J I ℂ) (a : J → ℂ) (b : I → ℂ) :
    star a ⬝ᵥ m.mulVec b = star (a ∘ e) ⬝ᵥ (m.submatrix e id).mulVec b :=
  (e.sum_comp (fun j => star (a j) * m.mulVec b j)).symm

end Wormholes.TracePairingData
