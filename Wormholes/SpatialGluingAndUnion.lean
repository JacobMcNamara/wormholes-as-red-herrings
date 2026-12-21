module

public import Wormholes.SpatialComponentMaps

/-!
# Disjoint union and gluing along the boundary

A map from M ⊔ N is a pair of maps from M and N. A map from the
region obtained by gluing M and N along A is such a pair agreeing
on every component of A. `BoundaryPushout` states this universal
property for the component maps without choosing an object of E
for their disjoint union.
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

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

open ComponentMaps
variable {M N Q : E}

namespace ComponentMaps

theorem post_id (x : ComponentMaps componentFunctor A T) : post componentFunctor x (𝟙 T) = x := by
  funext i
  exact Category.comp_id _

theorem post_comp (x : ComponentMaps componentFunctor A M) (f : M ⟶ T) (g : T ⟶ U) :
    post componentFunctor x (f ≫ g) = post componentFunctor (post componentFunctor x f) g := by
  funext i
  exact (Category.assoc _ _ _).symm

theorem post_nil (f : M ⟶ T) : post componentFunctor (nil.{w} componentFunctor M) f =
    nil componentFunctor T := by
  funext i
  exact PEmpty.elim i

end ComponentMaps

/-- A coproduct of two interiors with the given inclusions. -/
structure UnionCone (M N : E) where
  apex : E
  leftMap : M ⟶ apex
  rightMap : N ⟶ apex
  universal : ∀ {T : E} (f : M ⟶ T) (g : N ⟶ T),
    ∃! k : apex ⟶ T, leftMap ≫ k = f ∧ rightMap ≫ k = g

/-- A pushout along a family, with maps from every component of the common boundary. -/
structure BoundaryPushout (x : ComponentMaps componentFunctor A M) (y : ComponentMaps componentFunctor A N) where
  apex : E
  leftMap : M ⟶ apex
  rightMap : N ⟶ apex
  match_ends : post componentFunctor x leftMap = post componentFunctor y rightMap
  universal : ∀ {T : E} (f : M ⟶ T) (g : N ⟶ T),
    post componentFunctor x f = post componentFunctor y g → ∃! k : apex ⟶ T, leftMap ≫ k = f ∧ rightMap ≫ k = g

variable {x : ComponentMaps componentFunctor A M} {y : ComponentMaps componentFunctor A N}

theorem UnionCone.ext (p : UnionCone M N) {f g : p.apex ⟶ T}
    (hl : p.leftMap ≫ f = p.leftMap ≫ g) (hr : p.rightMap ≫ f = p.rightMap ≫ g) : f = g :=
  (p.universal (p.leftMap ≫ g) (p.rightMap ≫ g)).unique ⟨hl,hr⟩ ⟨rfl,rfl⟩

theorem BoundaryPushout.comm (p : BoundaryPushout x y) (f : p.apex ⟶ T) :
    post componentFunctor x (p.leftMap ≫ f) = post componentFunctor y (p.rightMap ≫ f) := by
  rw [post_comp, post_comp, p.match_ends]

theorem BoundaryPushout.ext (p : BoundaryPushout x y) {f g : p.apex ⟶ T}
    (hl : p.leftMap ≫ f = p.leftMap ≫ g) (hr : p.rightMap ≫ f = p.rightMap ≫ g) : f = g :=
  (p.universal _ _ (p.comm g)).unique ⟨hl,hr⟩ ⟨rfl,rfl⟩

end Wormholes.Spatial.Germ.Outward
