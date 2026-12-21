module

public import Wormholes.SourceEnrichedRadialLift

/-!
# Fibrations of diagonal nerves

A simplicial functor of simplicial groupoids with constant objects
induces a Kan fibration of diagonal nerves if it is an isofibration
on vertices and a Kan fibration on each simplicial hom space.

Given a relative horn, take its distinguished vertex as pivot. Lift
each arrow out of that vertex in its own hom space, then reconstruct
the full simplex by the groupoid law.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite HomotopicalAlgebra SimplexCategory Radial
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

private theorem ext_pivot {I C : Type*} [Category* C] [IsGroupoid C]
    {s t : Codiscrete I ⥤ C} {p : I} {w : C} (a : I → C)
    (hs : ∀ i, atVertex s i = a i) (ht : ∀ i, atVertex t i = a i)
    (h : atVertex s p = w) (l : atVertex t p = w)
    (e : ∀ i, edge s p i h (hs i) = edge t p i l (ht i)) : s = t := by
  have eq := (hs p).symm.trans h
  cases eq
  exact Radial.ext p a hs ht e

local notation "opZero" => op ⦋0⦌
local notation "c" P:arg n:arg => constant P (op ⦋n⦌)

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}} {η : P ⟶ Q}
  [∀ m, IsGroupoid (P.obj m)] [∀ m, IsGroupoid (Q.obj m)]
  {n : ℕ} {k : Fin (n + 2)} (p : Problem η k)
  {s : Simplex P (n + 1)} {a : Fin (n + 2) → P.obj opZero} (h : ∀ i, p.Point i (a i))
  (hs : ∀ i, atVertex s i = (c P (n + 1)).obj (a i))
  (he : ∀ i, p.Lifts (h k) (h i) (edge s k i (hs k) (hs i)))

include he in
omit [∀ m, IsGroupoid (Q.obj m)] in
private theorem on_face (i : Fin (n + 2)) (hi : i ≠ k) :
    pull (δ i) s = p.face i hi := by
  have hp : atVertex s ((δ i).toOrderHom (skip i k hi)) = (c P (n + 1)).obj (a k) := by
    change atVertex s (i.succAbove _) = _
    rw [skip_spec]
    exact hs k
  refine ext_pivot (fun l => (c P n).obj (a (i.succAbove l)))
    (fun l => vertex_pull (δ i) s l (hs _))
    (fun l => p.point_given (h _) i hi l rfl)
    (vertex_pull (δ i) s (skip i k hi) hp) ((h k).given i hi hi) ?_
  intro l
  refine (edge_restriction (δ i) rfl (skip_spec i k hi) rfl (hs _) (hs _) _ _).trans ?_
  refine ((he (i.succAbove l)).1 i ⟨hi,i.ne_succAbove l⟩).trans ?_
  exact edge_congr rfl rfl (skip_unique _ rfl)

include he in
omit [∀ m, IsGroupoid (P.obj m)] in
private theorem over_base : push η s = p.base := by
  refine Radial.ext k (fun i => (c Q (n + 1)).obj ((η.app opZero).toFunctor.obj (a i)))
    (fun i => vertex_push η s i (hs i)) (fun i => (h i).image) ?_
  intro i
  exact (edge_push η s k i (hs k) (hs i)).symm.trans (he i).2

theorem Problem.filler (H : FibrantMap η) :
    ∃ s : Simplex P (n + 1), (∀ i hi, pull (δ i) s = p.face i hi) ∧ push η s = p.base := by
  obtain ⟨a,h,t,ht,he⟩ := p.exists_radial H
  let z (i : Fin (n + 2)) := (c P (n + 1)).obj (a i)
  let s : Simplex P (n + 1) := diagram k z t
  have hs (i) : atVertex s i = z i := rfl
  have hd (i) : p.Lifts (h k) (h i) (edge s k i (hs k) (hs i)) := by
    rw [show edge s k i (hs k) (hs i) = t i from diagram_edge k z t ht i]
    exact he i
  exact ⟨s,on_face p h hs hd,over_base p h hs hd⟩

/-- Relative horn filling for the actual simplicial classifying spaces. -/
theorem FibrantMap.fibration (H : FibrantMap η) : Fibration (map η) := by
  rw [← Horn.fills_iff]
  intro n k x h y e
  exact Problem.filler (η := η) (k := k) ⟨x,h,y,e⟩ H

end Wormholes.Source.Diagonal
