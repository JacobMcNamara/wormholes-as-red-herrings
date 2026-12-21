module

public import Wormholes.GluingBoundaryMaps
public import Wormholes.SpatialIncomingDisjointUnion
public import Wormholes.SpatialPartialDuality

/-!
# Composition (3.2) and the super-trace (3.27)

Glue N : A ⟶ B and M : B ⟶ X along B. With both boundaries
written as outgoing, this identifies B with the copy of B^∨.
The condition on the test maps is equality on that pair.
All other components keep their maps.

Doing the same on a single endomorphism gives the super-trace.
The ordinary trace in (3.28) first composes with θ_B.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component

namespace BoundaryTest

variable (p : BoundaryTest hermitianData)

theorem asOutgoing_empty (p : BoundaryTest hermitianData) (A : Boundary.{w} Component) (a : p.Maps A) :
    pull p.componentFunctor (Boundary.appendEmpty (dual_empty hermitianData) A)
      (p.asOutgoing (nil p.componentFunctor p.target) a) = a :=
  pull_append _ _ _ _

theorem pull_inv {u : A ⟶ B} {a : p.Maps A} {b : p.Maps B}
    (h : pull p.componentFunctor u b = a) : pull p.componentFunctor (inv u) a = b := by
  rw [← h, ← pull_comp, IsIso.inv_hom_id, pull_id]

theorem pull_inverse {u : A ⟶ B} {a : p.Maps A} {b : p.Maps B}
    (h : pull p.componentFunctor u b = a) : pull p.componentFunctor (Groupoid.inv u) a = b := by
  rw [← h, ← pull_comp, Groupoid.inv_comp, pull_id]

theorem pull_assoc (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) :
    pull p.componentFunctor (Boundary.assoc A B X) (join p.componentFunctor a (join p.componentFunctor b x)) =
      join p.componentFunctor (join p.componentFunctor a b) x := by
  funext i
  rcases i with ((i | i) | i)
  · change p.componentFunctor.map (𝟙 _) ≫ a i = a i
    rw [p.componentFunctor.map_id, Category.id_comp]
  · change p.componentFunctor.map (𝟙 _) ≫ b i = b i
    rw [p.componentFunctor.map_id, Category.id_comp]
  · change p.componentFunctor.map (𝟙 _) ≫ x i = x i
    rw [p.componentFunctor.map_id, Category.id_comp]

theorem pull_shuffle (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) (y : p.Maps Y) :
    pull p.componentFunctor (shuffle hermitianData A B X Y) (p.asOutgoing (join p.componentFunctor a x)
      (join p.componentFunctor b y)) =
      join p.componentFunctor (p.asOutgoing a b) (p.asOutgoing x y) := by
  unfold asOutgoing
  erw [shuffle, pull_comp, pull_pair, pull_id, p.forgetArrowOfTime.incoming_join, pull_middle]

end BoundaryTest

namespace GluingDiagram

def composition (hermitianData : Boundary.HermitianData Component) (A B X : Boundary.{w} Component) :
    GluingDiagram hermitianData ((B.sum (hermitianData.dual A)).sum (X.sum (hermitianData.dual B)))
      (X.sum (hermitianData.dual A)) :=
  let u := paired (𝟙 (B.sum (hermitianData.dual A))) (Boundary.swap X (hermitianData.dual B)) ≫
    swapMiddle B (hermitianData.dual A) (hermitianData.dual B) X
  (reindex hermitianData u).seq (((identifyPair hermitianData B).tensor (reindex hermitianData (Boundary.swap
    (hermitianData.dual A) X))).seq
    (reindex hermitianData (inv (show X.sum (hermitianData.dual A) ⟶ _ from Boundary.unitL (X.sum
      (hermitianData.dual A))))))

def supertrace (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    GluingDiagram hermitianData (A.sum (hermitianData.dual A)) ((emptyBoundary).sum (hermitianData.dual
      emptyBoundary)) :=
  (identifyPair hermitianData A).seq (reindex hermitianData (Boundary.appendEmpty (dual_empty hermitianData)
    emptyBoundary))

variable (p : BoundaryTest hermitianData)

theorem sends_composition (a : p.Maps A) (b c : p.Maps B) (x : p.Maps X) :
    (composition hermitianData A B X).Sends p (join p.componentFunctor (p.asOutgoing a b) (p.asOutgoing c x))
      (p.asOutgoing a x) (b = c) := by
  unfold composition
  have h₀ := sends_identifyPair p c b
  have h₁ := sends_reindex (p := p) (Boundary.swap (hermitianData.dual A) X)
    (pull_swap p.componentFunctor (p.forgetArrowOfTime.incoming a) x)
  have h₂ := sends_reindex (p := p) _ (p.pull_inv (pull_unitL _ _ (p.asOutgoing a x)))
  refine (Sends.comp (sends_reindex _ ?_) ((h₀.tensor h₁).comp h₂)).iff (by simp)
  simp only [BoundaryTest.asOutgoing, pull_comp, pull_middle, pull_pair, pull_id, pull_swap]

theorem sends_supertrace (a b : p.Maps A) :
    (supertrace hermitianData A).Sends p (p.asOutgoing a b) (p.asOutgoing (nil p.componentFunctor p.target)
      (nil p.componentFunctor p.target)) (b = a) :=
  ((sends_identifyPair p a b).comp (sends_reindex _ (p.asOutgoing_empty emptyBoundary _))).iff (by simp)

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
