module

public import Wormholes.GluingMatching

/-!
# The permutation between two decompositions of the same matching

Changing the decomposition fixes the unglued components and carries each internal
edge to an internal edge. Its two ends may occur in either order.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Decomposition

variable (r s : Decomposition hermitianData A B)

/-- The reindexing passage between two choices of internal edges. -/
def change :
    B.sum (r.inside.sum (hermitianData.dual r.inside)) ⟶ B.sum (s.inside.sum (hermitianData.dual s.inside)) :=
  inv r.split ≫ s.split

theorem split_change : r.split ≫ r.change s = s.split := by
  rw [change, IsIso.hom_inv_id_assoc]

namespace Positions

variable {L M N : Type w}

/-- In split coordinates, through edges join the initial block to the
target. All other edges swap the two occurrences of an inside position. -/
def mate : (L ⊕ M ⊕ M) ⊕ L → (L ⊕ M ⊕ M) ⊕ L
  | .inl (.inl i) => .inr i
  | .inl (.inr x) => .inl (.inr x.swap)
  | .inr i => .inl (.inl i)

def pack : (L ⊕ M ⊕ M) ⊕ L ≃ (L ⊕ M) ⊕ (L ⊕ M) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr (.inl i)) => .inl (.inr i)
    | .inl (.inr (.inr i)) => .inr (.inr i)
    | .inr i => .inr (.inl i)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inl (.inr (.inl i))
    | .inr (.inl i) => .inr i
    | .inr (.inr i) => .inl (.inr (.inr i))
  left_inv := by rintro ((i | i | i) | i) <;> rfl
  right_inv := by rintro ((i | i) | (i | i)) <;> rfl

theorem pack_mate (j : (L ⊕ M ⊕ M) ⊕ L) : pack (mate j) = (pack j).swap := by
  rcases j with (i | i | i) | i <;> rfl

end Positions

open Positions (pack pack_mate)

def coords : A.Index ⊕ B.Index ≃ (B.Index ⊕ r.inside.Index ⊕ r.inside.Index) ⊕ B.Index :=
  Equiv.sumCongr r.split.indexEquiv (Equiv.refl _)

theorem arrange_coords (i : A.Index ⊕ B.Index) : r.arrange.indexEquiv i = pack (r.coords i) := by
  rcases i with j | j
  · rw [arrange, ← Groupoid.inv_eq_inv]
    change Sum.map id ((eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime B r.inside).symm).indexEquiv
      ∘ Sum.swap)
      ((Equiv.sumAssoc _ _ _) (Sum.inl ((Equiv.sumAssoc _ _ _).symm (r.split.indexEquiv j)))) =
      pack (Sum.inl (r.split.indexEquiv j))
    rw [sum_reverseArrowOfTime_index]
    rcases r.split.indexEquiv j with i | i | i <;> rfl
  · exact r.arrange_target j

theorem coords_mate (i : A.Index ⊕ B.Index) :
    r.coords (r.mate.indexEquiv i) = Positions.mate (r.coords i) := by
  apply pack.injective
  erw [pack_mate, ← r.arrange_coords, ← r.arrange_coords, r.mate_index]
  rfl

theorem coords_change (i : A.Index ⊕ B.Index) :
    Sum.map (r.change s).indexEquiv id (r.coords i) = s.coords i := by
  rcases i with j | j
  · exact congrArg Sum.inl
      (congrArg (fun u : A ⟶ B.sum (s.inside.sum (hermitianData.dual s.inside)) => u.indexEquiv j)
        (r.split_change s))
  · rfl

theorem change_preserves (h : r.rel = s.rel)
    (i : (B.Index ⊕ r.inside.Index ⊕ r.inside.Index) ⊕ B.Index) :
    Sum.map (r.change s).indexEquiv id (Positions.mate i) =
      Positions.mate (Sum.map (r.change s).indexEquiv id i) := by
  obtain ⟨k,rfl⟩ := r.coords.surjective i
  erw [← r.coords_mate, r.coords_change, r.coords_change, (r.rel_eq_iff_mate (s := s)).mp h,
    s.coords_mate]

theorem change_through (h : r.rel = s.rel) (i : B.Index) :
    (r.change s).indexEquiv (.inl i) = .inl i :=
  Sum.inl.inj (r.change_preserves s h (.inr i))

theorem change_internal (h : r.rel = s.rel) (i : r.inside.Index) :
    ∃ j : s.inside.Index ⊕ s.inside.Index,
      (r.change s).indexEquiv (.inr (.inl i)) = .inr j ∧ (r.change s).indexEquiv (.inr (.inr i)) =
        .inr j.swap := by
  have hc := r.change_preserves s h (.inl (.inr (.inl i)))
  change Sum.inl ((r.change s).indexEquiv (.inr (.inr i))) =
    Positions.mate (.inl ((r.change s).indexEquiv (.inr (.inl i)))) at hc
  cases he : (r.change s).indexEquiv (.inr (.inl i)) with
  | inl j => rw [he] at hc; cases hc
  | inr j =>
    rw [he] at hc
    exact ⟨j, rfl, Sum.inl.inj hc⟩

end GluingDiagram.Decomposition

end Wormholes.Spatial.Germ.Outward
