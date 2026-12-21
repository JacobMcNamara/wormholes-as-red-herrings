module

public import Wormholes.GluingByPairsPermutation

/-!
# Comparing the boundary identifications before gluing

A change of the decomposition of a gluing diagram permutes the
pairs of components to be identified. It either preserves or
exchanges the two members of each pair. Separate the pairs
according to these alternatives.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

/-- The outgoing boundary A ⊔ (U ⊔ U^∨) before gluing the two copies of U. -/
abbrev BoundaryBeforeGluing (hermitianData : Boundary.HermitianData Component) (A U : Boundary.{w} Component) :=
  A.sum (U.sum (hermitianData.dual U))

/-- A change of the boundary identification fixing A and preserving which components are paired, as tested by the maps on the components. -/
structure Change (hermitianData : Boundary.HermitianData Component) (A U V : Boundary.{w} Component) where
  map : BoundaryBeforeGluing hermitianData A U ⟶ BoundaryBeforeGluing hermitianData A V
  fixed : ∀ i : A.Index, map.indexEquiv (.inl i) = .inl i
  axis : U.Index → V.Index ⊕ V.Index
  first : ∀ i : U.Index, map.indexEquiv (.inr (.inl i)) = .inr (axis i)
  second : ∀ i : U.Index, map.indexEquiv (.inr (.inr i)) = .inr (axis i).swap
  testMaps : ∀ (p : BoundaryTest hermitianData) (a : p.Maps A) (y : p.Maps V), ∃ x : p.Maps U,
    pull p.componentFunctor map (join p.componentFunctor a (p.asOutgoing y y)) = join p.componentFunctor a
      (p.asOutgoing x x)

/-- The relative permutation of two decompositions has this property. -/
def Decomposition.changeOfEq (r s : Decomposition hermitianData A B) (h : r.rel = s.rel) :
    Change hermitianData B r.inside s.inside where
  map := r.change s
  fixed := r.change_through s h
  axis i := Classical.choose (r.change_internal s h i)
  first i := (Classical.choose_spec (r.change_internal s h i)).1
  second i := (Classical.choose_spec (r.change_internal s h i)).2
  testMaps p b y := by
    have hr : r.rel p (pull p.componentFunctor s.split (join p.componentFunctor b (p.asOutgoing y y))) b := by
      rw [h]
      exact ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := hr
    refine ⟨x, (pull_injective p.componentFunctor r.split) ?_⟩
    rw [← pull_comp, r.split_change, hx]

namespace Change

variable (d : Change hermitianData A U V)

def dest (i : U.Index) := Sum.elim id id (d.axis i)

theorem dest_injective : Function.Injective d.dest := by
  intro i j e
  have he : d.axis i = d.axis j ∨ d.axis i = (d.axis j).swap := by
    have k (x y : V.Index ⊕ V.Index) (h : Sum.elim id id x = Sum.elim id id y) :
        x = y ∨ x = y.swap := by
      rcases x with i|i <;> rcases y with j|j <;> change i = j at h <;> subst j <;> simp
    exact k _ _ e
  rcases he with h | h
  · have hk := d.map.indexEquiv.injective ((d.first i).trans ((congrArg Sum.inr h).trans (d.first j).symm))
    exact Sum.inl.inj (Sum.inr.inj hk)
  · have hk := d.map.indexEquiv.injective ((d.first i).trans ((congrArg Sum.inr h).trans (d.second j).symm))
    cases hk

theorem dest_surjective : Function.Surjective d.dest := by
  intro j
  obtain ⟨k,hk⟩ := d.map.indexEquiv.surjective (Sum.inr (Sum.inl j))
  rcases k with i | i | i
  · rw [d.fixed] at hk
    contradiction
  · erw [d.first i] at hk
    exact ⟨i, by unfold dest; rw [Sum.inr.inj hk]; rfl⟩
  · erw [d.second i] at hk
    have hs := congrArg Sum.swap (Sum.inr.inj hk)
    erw [Sum.swap_swap] at hs
    exact ⟨i, by unfold dest; erw [hs]; rfl⟩

def bijection : U.Index ≃ V.Index :=
  Equiv.ofBijective _ ⟨d.dest_injective,d.dest_surjective⟩

def direct (i : U.Index) : Prop := ∃ j, d.axis i = .inl j

theorem direct_first (i : U.Index) (hi : d.direct i) :
    d.map.indexEquiv (.inr (.inl i)) = .inr (.inl (d.dest i)) := by
  obtain ⟨j,hj⟩ := hi
  rw [d.first, dest, hj]
  rfl

theorem reverse_second (i : U.Index) (hi : ¬ d.direct i) :
    d.map.indexEquiv (.inr (.inr i)) = .inr (.inl (d.dest i)) := by
  rw [d.second, dest]
  cases h : d.axis i with
  | inl j => exact (hi ⟨j,h⟩).elim
  | inr j => rfl

end Change
end GluingDiagram

end Wormholes.Spatial.Germ.Outward
