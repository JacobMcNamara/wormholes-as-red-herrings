module

public import Wormholes.SpatialBoundaryMap
public import Wormholes.GermCoverReversal

/-!
# Conjugation, reversal of the arrow of time and deck transformations

In this example both operations keep the given components and
the germs of the covering spaces. The deck transformation acts
on every component, compatibly with permutations of components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.OrientedCoverWithNormal

open CategoryTheory

universe w u v

variable {V : Type*} {A B : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)}

def boundaryBar (V : Type*) :
    Boundary.{w} (OrientedCoverWithNormal.{u,v} V) ⥤ Boundary.{w} (OrientedCoverWithNormal.{u,v} V) :=
  Boundary.map (bar V)

theorem boundaryBar_involutive (V : Type*) :
    boundaryBar.{w,u,v} V ⋙ boundaryBar V = 𝟭 _ :=
  Boundary.map_involutive (bar V) (bar_involutive V)

theorem boundaryBar_twist (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)) :
    (boundaryBar V).map (Boundary.twist (deckIso V) A) =
      Boundary.twist (deckIso V) ((boundaryBar V).obj A) :=
  Boundary.map_twist (bar V) (deckIso V) (deckIso V) (fun X => Iso.ext (bar_interchange X)) A

theorem boundaryTwist_involutive (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)) :
    Boundary.twist (deckIso V) A ≫ Boundary.twist (deckIso V) A = 𝟙 A :=
  Boundary.twist_invol (deckIso V) (fun X => Iso.ext X.interchange_square) A

theorem boundaryTwist_natural (f : Boundary.ComponentwiseIso A B) :
    (show A ⟶ B from f) ≫ Boundary.twist (deckIso V) B =
      Boundary.twist (deckIso V) A ≫ (show A ⟶ B from f) :=
  Boundary.twist_natural (deckIso V) f

theorem boundaryTwist_pair (A B : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)) :
    Boundary.twist (deckIso V) (A.sum B) =
      Boundary.pair (Boundary.twist (deckIso V) A) (Boundary.twist (deckIso V) B) :=
  Boundary.twist_pair (deckIso V) A B

/-- A single point of the slice on any piece witnesses the nonidentity deck change. -/
theorem boundaryTwist_ne (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V))
    (h : ∃ i, Nonempty (A.piece i).cover.total.slice) :
    Boundary.twist (deckIso V) A ≠ 𝟙 A := by
  intro he
  obtain ⟨i, hi⟩ := h
  have hf : (⟨Boundary.twist (deckIso V) A, rfl⟩ :
      {r : Boundary.ComponentwiseIso A A // r.indexEquiv = Equiv.refl _}) = ⟨Boundary.ident A, rfl⟩ :=
    Subtype.ext he
  have hc : (A.piece i).interchange = 𝟙 (A.piece i) :=
    congrArg (fun r => (Boundary.fixedRelabelEquiv A r i).hom) hf
  exact (A.piece i).cover.deck_ne_refl
    (congrArg (fun k : Change (A.piece i) (A.piece i) => k.germ.top) hc)

def boundaryReverseArrowOfTime (V : Type*) [AddCommGroup V] :
    Boundary.{w} (OrientedCoverWithNormal.{u,v} V) ⥤ Boundary.{w} (OrientedCoverWithNormal.{u,v} V) :=
  Boundary.map (reverseArrowOfTime V)

theorem boundaryReverseArrowOfTime_involutive (V : Type*) [AddCommGroup V] :
    boundaryReverseArrowOfTime.{w,u,v} V ⋙ boundaryReverseArrowOfTime V = 𝟭 _ :=
  Boundary.map_involutive (reverseArrowOfTime V) (reverseArrowOfTime_involutive V)

theorem boundaryBar_reverseArrowOfTime (V : Type*) [AddCommGroup V] :
    boundaryBar.{w,u,v} V ⋙ boundaryReverseArrowOfTime V = boundaryReverseArrowOfTime V ⋙ boundaryBar V :=
  Boundary.map_commute (bar V) (reverseArrowOfTime V) (bar_reverseArrowOfTime V)

theorem boundaryReverseArrowOfTime_twist [AddCommGroup V] (A : Boundary.{w} (OrientedCoverWithNormal.{u,v} V)) :
    (boundaryReverseArrowOfTime V).map (Boundary.twist (deckIso V) A) =
      Boundary.twist (deckIso V) ((boundaryReverseArrowOfTime V).obj A) :=
  Boundary.map_twist (reverseArrowOfTime V) (deckIso V) (deckIso V) (fun X =>
    Iso.ext (reverseArrowOfTime_interchange X)) A

end Wormholes.Spatial.Germ.OrientedCoverWithNormal
