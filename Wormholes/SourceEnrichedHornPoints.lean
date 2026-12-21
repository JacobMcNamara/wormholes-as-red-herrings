module

public import Wormholes.SourceEnrichedEdgeLift
public import Wormholes.SourceEnrichedDoubleHorn

/-!
# Vertices in a relative horn of the diagonal nerve

A vertex which occurs on one prescribed face has a well-defined
object upstairs. The matching condition on faces identifies all
its occurrences. Constancy of objects ensures the prescribed image
in the simplex downstairs.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite HomotopicalAlgebra SimplexCategory Radial
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

local notation "opZero" => op ⦋0⦌
local notation "c" P:arg n:arg => constant P (op ⦋n⦌)

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}} {η : P ⟶ Q}
  {n : ℕ} {k : Fin (n + 2)}

/-- A lifting problem with one face missing. -/
structure Problem (η : P ⟶ Q) (k : Fin (n + 2)) where
  face : ∀ i, i ≠ k → Simplex P n
  matching : Horn.Matching (nerve P) face
  base : Simplex Q (n + 1)
  over : ∀ i hi, push η (face i hi) = pull (δ i) base

def skip (i j : Fin (n + 2)) (h : i ≠ j) : Fin (n + 1) :=
  (Fin.exists_succAbove_eq h.symm).choose

@[simp]
theorem skip_spec (i j : Fin (n + 2)) (h : i ≠ j) :
    i.succAbove (skip i j h) = j := (Fin.exists_succAbove_eq h.symm).choose_spec

theorem skip_unique {i j : Fin (n + 2)} {l : Fin (n + 1)} (h : i ≠ j)
    (e : i.succAbove l = j) : skip i j h = l :=
  Fin.succAbove_right_injective ((skip_spec i j h).trans e.symm)

namespace Problem

variable (p : Problem η k) {x y : P.obj opZero} {j : Fin (n + 2)}

local notation "componentFunctor" => Cat.Hom.toFunctor (η.app opZero)

/-- A choice of vertex above `j`, agreeing on each face containing it. -/
structure Point (j : Fin (n + 2)) (x : P.obj opZero) : Prop where
  given : ∀ i (hi : i ≠ k) (hj : i ≠ j),
    atVertex (p.face i hi) (skip i j hj) = (c P n).obj x
  image : atVertex p.base j = (c Q (n + 1)).obj ((componentFunctor).obj x)

theorem point_given (d : p.Point j x) (i : Fin (n + 2)) (hi : i ≠ k) (l : Fin (n + 1))
    (e : i.succAbove l = j) : atVertex (p.face i hi) l = (c P n).obj x := by
  have h : i ≠ j := e ▸ i.ne_succAbove l
  rw [← skip_unique h e]
  exact d.given i hi h

theorem point_exists (H : FibrantMap η) (i : Fin (n + 2)) (hi : i ≠ k) (hj : i ≠ j) :
    ∃ x, p.Point j x := by
  obtain ⟨x,hx⟩ := (H.source _).surjective (atVertex (p.face i hi) (skip i j hj))
  refine ⟨x,?_,?_⟩
  · intro l hl hl'
    obtain ⟨z,hz⟩ := (H.source _).surjective (atVertex (p.face l hl) (skip l j hl'))
    rw [← hz]
    apply congrArg _
    apply (H.source opZero).injective
    let a := SimplexCategory.const ⦋0⦌ ⦋n⦌ (skip i j hj)
    let b := SimplexCategory.const ⦋0⦌ ⦋n⦌ (skip l j hl')
    have eq : pull a (p.face i hi) = pull b (p.face l hl) := p.matching i hi l hl 0 a b (by
      change SimplexCategory.const _ _ (i.succAbove (skip i j hj)) =
        SimplexCategory.const _ _ (l.succAbove (skip l j hl'))
      rw [skip_spec,skip_spec])
    exact (vertex_pull b _ 0 hz.symm).symm.trans
      ((congrArg (fun s => atVertex s 0) eq.symm).trans (vertex_pull a _ 0 hx.symm))
  · obtain ⟨z,hz⟩ := (H.target _).surjective (atVertex p.base j)
    rw [← hz]
    apply congrArg _
    apply (H.target (op ⦋n⦌)).injective
    have hd := vertex_pull (δ i) p.base (skip i j hj) (x := z) (by
      change atVertex p.base (i.succAbove _) = _
      rw [skip_spec,hz])
    rw [← p.over i hi] at hd
    exact hd.symm.trans (vertex_push η _ _ hx.symm)

theorem pivot_exists (H : FibrantMap η) : ∃ x, p.Point k x := by
  obtain ⟨i,hi⟩ := exists_ne k
  exact p.point_exists H i hi hi

end Problem
end Wormholes.Source.Diagonal
