module

public import Wormholes.SourceEnrichedHornPoints

/-!
# Radial arrows on overlapping faces of a horn

Each prescribed face contains the vertex indexed by the missing
face. For each other vertex, the arrows from this pivot on faces
containing both vertices give a compatible family in one vertical
hom space. To check compatibility, first compare the two arrows
on the full intersection of the faces, then restrict further.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite HomotopicalAlgebra SimplexCategory Radial
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

local notation "opZero" => op ⦋0⦌
local notation "c" P:arg n:arg => constant P (op ⦋n⦌)

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}} {η : P ⟶ Q}
  {m n : ℕ} {x y : P.obj opZero}

/-- Two restrictions agree on the arrow between any two common vertices. -/
theorem edge_square {s t : Simplex P n} {a b : ⦋m⦌ ⟶ ⦋n⦌} (e : pull a s = pull b t)
    {i j i' j' : Fin (n + 1)}
    (hi : ∃ l, a.toOrderHom l = i ∧ b.toOrderHom l = i')
    (hj : ∃ l, a.toOrderHom l = j ∧ b.toOrderHom l = j')
    (h : atVertex s i = (c P n).obj x) (l : atVertex s j = (c P n).obj y)
    (h' : atVertex t i' = (c P n).obj x) (l' : atVertex t j' = (c P n).obj y) :
    (vertical P x y).map a.op (edge s _ _ h l) = (vertical P x y).map b.op (edge t _ _ h' l') := by
  obtain ⟨r,rfl,rfl⟩ := hi
  obtain ⟨u,rfl,rfl⟩ := hj
  rw [edge_pull,edge_pull]
  exact edge_congr e rfl rfl

theorem edge_restriction {s : Simplex P n} {t : Simplex P m} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (e : t = pull a s) {i j : Fin (n + 1)} {i' j' : Fin (m + 1)}
    (hi : a.toOrderHom i' = i) (hj : a.toOrderHom j' = j)
    (h : atVertex s i = (c P n).obj x) (l : atVertex s j = (c P n).obj y)
    (h' : atVertex t i' = (c P m).obj x) (l' : atVertex t j' = (c P m).obj y) :
    edge t _ _ h' l' = (vertical P x y).map a.op (edge s _ _ h l) := by
  subst t i j
  exact (edge_pull a s i' j' h l).symm

private theorem common {i j : Fin (n + 3)} (t : Fin (n + 2)) (h : i ≠ j)
    (h' : i.succAbove t ≠ j) :
    ∃ l, (δ t).toOrderHom l = skip i j h ∧
      (Horn.cross i t).toOrderHom l = skip (i.succAbove t) j h' := by
  have ht : t ≠ skip i j h := fun e => h' ((congrArg i.succAbove e).trans (skip_spec _ _ h))
  refine ⟨skip t _ ht,skip_spec _ _ ht,?_⟩
  symm
  apply skip_unique
  change (Horn.cross i t ≫ δ (i.succAbove t)).toOrderHom _ = j
  rw [Horn.cross_spec]
  exact (congrArg i.succAbove (skip_spec _ _ ht)).trans (skip_spec _ _ h)

namespace Problem

variable {k j : Fin (n + 2)} (p : Problem η k) (d : p.Point k x) (l : p.Point j y)

local notation "componentFunctor" => Cat.Hom.toFunctor (η.app opZero)

def radial (i : Fin (n + 2)) (hi : i ≠ k ∧ i ≠ j) : (vertical P x y) _⦋n⦌ :=
  edge (p.face i hi.1) _ _ (d.given i hi.1 hi.1) (l.given i hi.1 hi.2)

def downstairs : (vertical Q ((componentFunctor).obj x) ((componentFunctor).obj y)) _⦋n + 1⦌ :=
  edge p.base k j d.image l.image

theorem radial_over (i : Fin (n + 2)) (hi : i ≠ k ∧ i ≠ j) :
    (mapVertical η x y).app _ (p.radial d l i hi) =
      (vertical Q ((componentFunctor).obj x) ((componentFunctor).obj y)).δ i (p.downstairs d l) := by
  unfold radial downstairs
  rw [edge_push]
  exact edge_restriction (δ i) (p.over i hi.1) (skip_spec i k hi.1) (skip_spec i j hi.2)
    d.image l.image _ _

variable {k' j' : Fin (n + 3)} (q : Problem η k') (d' : q.Point k' x) (l' : q.Point j' y)

theorem radial_matching : Horn.Matching (vertical P x y) (q.radial d' l') := by
  intro i hi r hr m a b hab
  by_cases h : r = i
  · subst r
    rw [(cancel_mono _).mp hab]
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
  obtain ⟨u,rfl,rfl⟩ := Horn.factor_cross hab
  rw [← Horn.map_comp,← Horn.map_comp]
  apply congrArg _
  have ht : pull (δ t) (q.face i hi.1) = pull (Horn.cross i t)
      (q.face (i.succAbove t) hr.1) :=
    q.matching i hi.1 _ hr.1 n _ _ (Horn.cross_spec i t).symm
  exact edge_square ht (common t hi.1 hr.1) (common t hi.2 hr.2)
    (d'.given i hi.1 hi.1) (l'.given i hi.1 hi.2) (d'.given _ hr.1 hr.1) (l'.given _ hr.1 hr.2)

end Problem
end Wormholes.Source.Diagonal
