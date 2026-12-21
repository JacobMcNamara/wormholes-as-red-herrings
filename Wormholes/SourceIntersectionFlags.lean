module

public import Wormholes.SourceIntersectionCover

/-!
# Flags in the covering diagram of an intersection

A nondegenerate simplex is a vertex or one of two edges.
There are no omitted nondegenerate higher simplices.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable {F : Diagram.{u,v,w} Cᵒᵖ} {J : GrothendieckTopology C}
  {O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}

variable (sq : IsPullback p q (f false) (f true))

namespace Span

open Node


universe l
variable {R : Type}

def vertex (i : Node.{b}) : (patches.{u,v,b} sq).Flag R i := .one trivial

def arm (i : Bool) (t : R) : (patches.{u,v,b} sq).Flag R both :=
  .cons (b := some (side i)) trivial t (.one trivial)

def overlapInclusion (i : Bool) : (patches.{u,v,b} sq).Tail R (side i) both := .one trivial

def cases_tail
    {M : ∀ i j : Node.{b}, (patches.{u,v,b} sq).Tail R i j → Sort l}
    (m : ∀ i, M (side i) both (overlapInclusion sq i)) (i j : Node.{b}) (r : (patches.{u,v,b} sq).Tail R i j) :
    M i j r := by
  cases r with
  | one a =>
    cases i with
    | both => exact False.elim a
    | side x =>
      cases j with
      | side => exact False.elim a
      | both => exact m x
  | @cons _ k _ a t r =>
    have e := r.rel (patches.{u,v,b} sq)
    cases k with
    | none => exact False.elim a
    | some k =>
      cases k <;> cases i <;> cases j <;> first | exact False.elim a | exact False.elim e

def cases_flag
    {M : ∀ i : Node.{b}, (patches.{u,v,b} sq).Flag R i → Sort l}
    (v : ∀ i, M i (vertex sq i)) (e : ∀ i t, M both (arm sq i t))
    (i : Node.{b}) (r : (patches.{u,v,b} sq).Flag R i) : M i r := by
  cases r with
  | one => exact v i
  | @cons _ j _ a t q =>
    cases j with
    | none => exact False.elim a
    | some j =>
      exact cases_tail sq (M := fun j i q =>
        M i (.cons (b := some j) trivial t q)) (fun j => e j t) j i q

theorem only_vertex (i : Bool) (r : (patches.{u,v,b} sq).Flag R (side i)) :
    r = vertex sq (side i) := by
  cases r with
  | one => rfl
  | @cons _ j _ a t q =>
    have e := q.rel (patches.{u,v,b} sq)
    cases j with
    | none => exact False.elim a
    | some j => cases j <;> exact False.elim e

end Span
end Wormholes.Source.Coherent
