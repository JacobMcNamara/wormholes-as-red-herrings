module

public import Wormholes.SpatialOutwardEnds

/-!
# Boundary maps on the connected components

For 𝓧-manifolds, F assigns the germ of spacetime to a connected
spatial manifold. A family of maps from these germs to T specifies
a map out of the disjoint union. Changing the boundary identification
both permutes components and precomposes with the isomorphism on
each component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

abbrev ComponentMaps (componentFunctor : Component ⥤ E) (A : Boundary.{w} Component) (T : E) :=
  ∀ i : A.Index, componentFunctor.obj (A.piece i) ⟶ T

namespace ComponentMaps

variable (componentFunctor : Component ⥤ E)

def pull (f : A ⟶ B) (y : ComponentMaps componentFunctor B T) : ComponentMaps componentFunctor A T :=
  fun i => componentFunctor.map (f.onPiece i).hom ≫ y (f.indexEquiv i)

def join (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) :
    ComponentMaps componentFunctor (A.sum B) T
  | .inl i => x i
  | .inr j => y j

def left (x : ComponentMaps componentFunctor (A.sum B) T) : ComponentMaps componentFunctor A T := fun i =>
    x (.inl i)
def right (x : ComponentMaps componentFunctor (A.sum B) T) : ComponentMaps componentFunctor B T := fun i =>
    x (.inr i)
def nil (T : E) : ComponentMaps componentFunctor (Boundary.empty.{w} Component) T := fun i => PEmpty.elim i

def post (x : ComponentMaps componentFunctor A T) (f : T ⟶ U) : ComponentMaps componentFunctor A U := fun i =>
    x i ≫ f

theorem pull_id (x : ComponentMaps componentFunctor A T) : pull componentFunctor (𝟙 A) x = x := by
  funext i
  exact (congrArg (fun f => f ≫ x i) (componentFunctor.map_id _)).trans (Category.id_comp _)

theorem pull_comp (f : A ⟶ B) (g : B ⟶ X) (x : ComponentMaps componentFunctor X T) :
    pull componentFunctor (f ≫ g) x = pull componentFunctor f (pull componentFunctor g x) := by
  funext i
  change componentFunctor.map ((f.onPiece i).hom ≫ (g.onPiece (f.indexEquiv i)).hom) ≫ x (g.indexEquiv
    (f.indexEquiv i)) = _
  rw [componentFunctor.map_comp, Category.assoc]
  rfl

theorem pull_injective (f : A ⟶ B) : Function.Injective (pull componentFunctor (T := T) f) := by
  intro x y h
  have e := congrArg (pull componentFunctor (inv f)) h
  rwa [← pull_comp, ← pull_comp, IsIso.inv_hom_id, pull_id, pull_id] at e

theorem pull_pair (f : A ⟶ B) (g : X ⟶ Y) (x : ComponentMaps componentFunctor B T)
    (y : ComponentMaps componentFunctor Y T) :
    pull componentFunctor (paired f g) (join componentFunctor x y) = join componentFunctor
      (pull componentFunctor f x) (pull componentFunctor g y) := by
  funext i
  cases i <;> rfl

theorem join_left (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) :
    left componentFunctor (join componentFunctor x y) = x := rfl
theorem join_right (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) :
    right componentFunctor (join componentFunctor x y) = y := rfl

theorem join_split (x : ComponentMaps componentFunctor (A.sum B) T) : join componentFunctor
    (left componentFunctor x) (right componentFunctor x) = x := by
  funext i
  cases i <;> rfl

theorem join_eq {x x' : ComponentMaps componentFunctor A T} {y y' : ComponentMaps componentFunctor B T} :
    join componentFunctor x y = join componentFunctor x' y' ↔ x = x' ∧ y = y' := by
  exact ⟨fun h => ⟨congrArg (left componentFunctor) h, congrArg (right componentFunctor) h⟩,
    fun h => by rw [h.1,h.2]⟩

theorem post_pull (u : A ⟶ B) (x : ComponentMaps componentFunctor B T) (f : T ⟶ U) :
    post componentFunctor (pull componentFunctor u x) f = pull componentFunctor u (post componentFunctor x
      f) := by
  funext i
  exact Category.assoc _ _ _

theorem post_join (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) (f : T ⟶ U) :
    post componentFunctor (join componentFunctor x y) f = join componentFunctor (post componentFunctor x f)
      (post componentFunctor y f) := by
  funext i
  cases i <;> rfl

end ComponentMaps

end Wormholes.Spatial.Germ.Outward
