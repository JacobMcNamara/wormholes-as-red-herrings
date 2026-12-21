module

public import Wormholes.SpatialBoundary

/-! # The unit isomorphisms, associator and symmetry of disjoint union -/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {C : Type u} [Category.{v} C]

/-- Insert the empty boundary on the left. -/
def unitL (A : Boundary.{w} C) : ComponentwiseIso A ((empty C).sum A) :=
  ⟨(Equiv.emptySum PEmpty.{w + 1} A.Index).symm, fun _ => Iso.refl _⟩

/-- Insert the empty boundary on the right. -/
def unitR (A : Boundary.{w} C) : ComponentwiseIso A (A.sum (empty C)) :=
  ⟨(Equiv.sumEmpty A.Index PEmpty.{w + 1}).symm, fun _ => Iso.refl _⟩

/-- Reassociate three boundaries, retaining each connected piece. -/
def assoc (A B D : Boundary.{w} C) : ComponentwiseIso ((A.sum B).sum D) (A.sum (B.sum D)) :=
  ⟨Equiv.sumAssoc A.Index B.Index D.Index, fun
    | .inl (.inl _) => Iso.refl _
    | .inl (.inr _) => Iso.refl _
    | .inr _ => Iso.refl _⟩

/-- The reverse reassociation, again retaining each connected piece. -/
def reassoc (A B D : Boundary.{w} C) : ComponentwiseIso (A.sum (B.sum D)) ((A.sum B).sum D) :=
  ⟨(Equiv.sumAssoc A.Index B.Index D.Index).symm, fun
    | .inl _ => Iso.refl _
    | .inr (.inl _) => Iso.refl _
    | .inr (.inr _) => Iso.refl _⟩

/-- Exchange the two index summands without changing their pieces. -/
def swap (A B : Boundary.{w} C) : ComponentwiseIso (A.sum B) (B.sum A) :=
  ⟨Equiv.sumComm A.Index B.Index, fun
    | .inl _ => Iso.refl _
    | .inr _ => Iso.refl _⟩

/-- A relabeling consists exactly of an index equivalence and component isomorphisms. -/
def relabelEquiv (A B : Boundary.{w} C) :
    ComponentwiseIso A B ≃ (Σ e : A.Index ≃ B.Index, ∀ i, A.piece i ≅ B.piece (e i)) where
  toFun f := ⟨f.indexEquiv, f.onPiece⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Wormholes.Spatial.Boundary
