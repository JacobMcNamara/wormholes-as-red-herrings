module

public import Wormholes.SpatialBoundaryOutward
public import Mathlib.Logic.Equiv.Set
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Induction on finite families of spatial components

A nonempty boundary can be relabeled as the sum of one selected
component and the family on the complementary index set. This gives
an induction principle that does not fix an ordering of the components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory
open scoped Classical

universe w u v

variable {Component : Type u}

def singleton (X : Component) : Boundary.{w} Component where
  Index := PUnit
  piece _ := X

def erasePiece (A : Boundary.{w} Component) (i : A.Index) : Boundary.{w} Component where
  Index := {j : A.Index // j ≠ i}
  piece j := A.piece j.val

theorem card_erasePiece_lt (A : Boundary.{w} Component) (i : A.Index) :
    Nat.card (A.erasePiece i).Index < Nat.card A.Index := by
  let := Fintype.ofFinite A.Index
  change Nat.card {j : A.Index // j ≠ i} < Nat.card A.Index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := i) (p := fun j => j ≠ i) (fun h => h rfl)

variable [Groupoid.{v} Component]

/-- Both summands retain their original pieces, with identity identifications. -/
def splitPiece (A : Boundary.{w} Component) (i : A.Index) :
    (singleton (A.piece i)).sum (A.erasePiece i) ⟶ A where
  indexEquiv := (Equiv.sumCongr (Equiv.Set.singleton i).symm
      (Equiv.refl {j : A.Index // j ≠ i})).trans (Equiv.sumCompl (fun j => j = i))
  onPiece
    | .inl _ => Iso.refl _
    | .inr _ => Iso.refl _

theorem family_induction (p : Boundary.{w} Component → Prop) (he : p (empty Component))
    (hs : ∀ X : Component, p (singleton X)) (hadd : ∀ A B, p A → p B → p (A.sum B))
    (hmove : ∀ {A B}, (A ⟶ B) → p A → p B) (A : Boundary.{w} Component) : p A := by
  generalize hn : Nat.card A.Index = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases isEmpty_or_nonempty A.Index with h | h
    · let : IsEmpty (empty.{w} Component).Index := by change IsEmpty PEmpty; infer_instance
      let f : empty.{w} Component ⟶ A := ⟨Equiv.equivOfIsEmpty _ _,fun j => isEmptyElim j⟩
      exact hmove f he
    · obtain ⟨i⟩ := h
      have hlt := (card_erasePiece_lt A i).trans_eq hn
      exact hmove (splitPiece A i)
        (hadd _ _ (hs (A.piece i)) (ih _ hlt (A.erasePiece i) rfl))

end Wormholes.Spatial.Boundary
