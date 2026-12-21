module

public import Wormholes.SourceEnrichedHornEdges

/-!
# Lifting the radial arrows of a horn

In dimension one, choose the second object while lifting a path.
In higher dimensions, choose the object from a given face and fill
the two-missing-face lifting problem in the prescribed hom space.
The arrow at the pivot itself can always be taken to be the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal.Problem

open CategoryTheory Opposite HomotopicalAlgebra SimplexCategory Radial
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

local notation "opZero" => op ⦋0⦌
local notation "c" P:arg n:arg => constant P (op ⦋n⦌)

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}} {η : P ⟶ Q}
  {n : ℕ} {k j : Fin (n + 2)} (p : Problem η k) {x y : P.obj opZero}

def Lifts (d : p.Point k x) (l : p.Point j y) (a : (vertical P x y) _⦋n + 1⦌) : Prop :=
  (∀ i hi, (vertical P x y).δ i a = p.radial d l i hi) ∧
    (mapVertical η x y).app _ a = p.downstairs d l

private theorem two (i j k : Fin 2) (hi : i ≠ k) (hj : j ≠ k) : i = j :=
  (by decide : ∀ i j k : Fin 2, i ≠ k → j ≠ k → i = j) i j k hi hj

theorem exists_arrow (H : FibrantMap η) (d : p.Point k x) (hj : j ≠ k) :
    ∃ y, ∃ l : p.Point j y, ∃ a, p.Lifts d l a := by
  cases n with
  | zero =>
    obtain ⟨z,hz⟩ := (H.target (op ⦋1⦌)).surjective (atVertex p.base j)
    let b : (vertical Q ((η.app opZero).toFunctor.obj x) z) _⦋1⦌ := edge p.base k j d.image hz.symm
    obtain ⟨y,rfl,a,ha⟩ := H.lift_edge x z b
    have l : p.Point j y :=
      ⟨fun i hi hi' => (hi' (two i j k hi hj)).elim,hz.symm⟩
    exact ⟨y,l,a,fun i hi => (hi.2 (two i j k hi.1 hj)).elim,eq_of_heq ha⟩
  | succ n =>
    obtain ⟨i,hi,hi'⟩ := Fin.exists_ne_and_ne_of_two_lt k j (by omega)
    obtain ⟨y,l⟩ := p.point_exists H i hi hi'
    have : Fibration (mapVertical η x y) := H.hom x y
    exact ⟨y,l,Horn.double _ _ (p.radial_matching d l) _ (p.radial_over d l) hj⟩

theorem exists_points (H : FibrantMap η) :
    ∃ a : Fin (n + 2) → P.obj opZero, ∃ h : ∀ i, p.Point i (a i),
      ∀ j, j ≠ k → ∃ t, p.Lifts (h k) (h j) t := by
  obtain ⟨x,d⟩ := p.pivot_exists H
  have aux (j : Fin (n + 2)) :
      ∃ y, ∃ l : p.Point j y, (j = k → y = x) ∧ (j ≠ k → ∃ t, p.Lifts d l t) := by
    by_cases hj : j = k
    · subst j
      exact ⟨x,d,fun _ => rfl,fun hn => (hn rfl).elim⟩
    obtain ⟨y,l,t,ht⟩ := p.exists_arrow H d hj
    exact ⟨y,l,fun he => (hj he).elim,fun _ => ⟨t,ht⟩⟩
  choose a h ha using aux
  have e : a k = x := (ha k).1 rfl
  subst x
  exact ⟨a,h,fun j => (ha j).2⟩

theorem lifts_id (d : p.Point k x) :
    p.Lifts d d (𝟙 ((c P (n + 1)).obj x)) := by
  constructor
  · intro i hi
    exact (vertical_id P x (δ i).op).trans (edge_self _ _ _).symm
  · exact (mapVertical_id η x _).trans (edge_self _ _ _).symm

theorem exists_radial (H : FibrantMap η) :
    ∃ a : Fin (n + 2) → P.obj opZero, ∃ h : ∀ i, p.Point i (a i),
      ∃ t : ∀ i, (vertical P (a k) (a i)) _⦋n + 1⦌,
        t k = 𝟙 ((c P (n + 1)).obj (a k)) ∧ ∀ i, p.Lifts (h k) (h i) (t i) := by
  obtain ⟨a,h,ha⟩ := p.exists_points H
  let t (i : Fin (n + 2)) : (vertical P (a k) (a i)) _⦋n + 1⦌ :=
    if e : i = k then e.symm ▸ 𝟙 ((c P (n + 1)).obj (a k)) else (ha i e).choose
  refine ⟨a,h,t,?_,?_⟩
  · simp [t]
    rfl
  intro i
  by_cases hi : i = k
  · subst i
    simpa only [t,dite_eq_left rfl] using p.lifts_id (h k)
  · simpa only [t,dite_eq_right hi] using (ha i hi).choose_spec

end Wormholes.Source.Diagonal.Problem
