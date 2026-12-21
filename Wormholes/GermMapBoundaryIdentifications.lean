module

public import Wormholes.GermBordismRep
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Applying a functor to the boundary identifications

Keep the groupoid of regions fixed and apply F to the incoming and
outgoing identifications. If F is injective on the automorphism
groups of both ends, two representatives whose images agree up to
isomorphism already agree up to isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.BordismRep

open CategoryTheory

universe u v w z a b

variable {Component : Type u} [Groupoid.{v} Component] {D : Type w} [Groupoid.{z} D]
  {E : Type a} [Groupoid.{b} E] {I O : D ⥤ Component} {A B A' B' : Component}
  (F : Component ⥤ E)

def mapBoundaryIdentifications (p : BordismRep I O A B) :
    BordismRep (I ⋙ F) (O ⋙ F) (F.obj A) (F.obj B) :=
  ⟨p.representative, F.map p.incomingIso, F.map p.outgoingIso⟩

theorem mapBoundaryIdentifications_matches {p q : BordismRep I O A B} (h : p.Matches q) :
    (mapBoundaryIdentifications F p).Matches (mapBoundaryIdentifications F q) := by
  obtain ⟨f,hi,ho⟩ := h
  refine ⟨f, ?_, ?_⟩
  · exact (F.map_comp p.incomingIso (I.map f)).symm.trans (congrArg F.map hi)
  · exact (F.map_comp p.outgoingIso (O.map f)).symm.trans (congrArg F.map ho)

def mapClass : Class I O A B → Class (I ⋙ F) (O ⋙ F) (F.obj A) (F.obj B) :=
  Quotient.map (mapBoundaryIdentifications F) (fun _ _ => mapBoundaryIdentifications_matches F)

theorem mapClass_present (p : BordismRep I O A B) :
    mapClass F (present p) = present (mapBoundaryIdentifications F p) := rfl

theorem mapClass_relabelBoundaries (u : A' ⟶ A) (v : B ⟶ B') (x : Class I O A B) :
    mapClass F (relabelBoundaries u v x) = relabelBoundaries (F.map u) (F.map v) (mapClass F x) := by
  obtain ⟨p,rfl⟩ := presentation x
  simp only [relabelBoundaries_present, mapClass_present, mapBoundaryIdentifications, change, F.map_comp,
    F.map_inv]

theorem mapClass_post (v : B ⟶ B') (x : Class I O A B) :
    mapClass F (post v x) = post (F.map v) (mapClass F x) := by
  rw [post, mapClass_relabelBoundaries, F.map_id, post]

/-- A test involving only automorphisms in the two prescribed coordinates. -/
theorem mapBoundaryIdentifications_matches_iff (p q : BordismRep I O A B)
    (hA : Function.Injective (F.map : (A ⟶ A) → (F.obj A ⟶ F.obj A)))
    (hB : Function.Injective (F.map : (B ⟶ B) → (F.obj B ⟶ F.obj B))) :
    (mapBoundaryIdentifications F p).Matches (mapBoundaryIdentifications F q) ↔ p.Matches q := by
  refine ⟨fun h => ?_, mapBoundaryIdentifications_matches F⟩
  obtain ⟨f,hi,ho⟩ := (matches_iff _ _).mp h
  apply (matches_iff _ _).mpr
  refine ⟨f, hA ?_, hB ?_⟩
  · simp only [F.map_comp, F.map_inv, F.map_id]
    exact hi
  · simp only [F.map_comp, F.map_inv, F.map_id]
    exact ho

theorem mapClass_injective_of_ends
    (hA : Function.Injective (F.map : (A ⟶ A) → (F.obj A ⟶ F.obj A)))
    (hB : Function.Injective (F.map : (B ⟶ B) → (F.obj B ⟶ F.obj B))) :
    Function.Injective (mapClass F (I := I) (O := O) (A := A) (B := B)) := by
  intro x y h
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  rw [mapClass_present, mapClass_present, present_eq] at h
  exact present_eq.mpr ((mapBoundaryIdentifications_matches_iff F p q hA hB).mp h)

theorem mapClass_injective [F.Faithful] :
    Function.Injective (mapClass F (I := I) (O := O) (A := A) (B := B)) :=
  mapClass_injective_of_ends F F.map_injective F.map_injective

end Wormholes.Spatial.Germ.BordismRep
