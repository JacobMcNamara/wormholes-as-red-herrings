module

public import Wormholes.SpatialGluingAndUnion

/-!
# Recognizing a bordism by its boundary maps

The functor R takes a region to its boundary. The functor F takes
a connected spatial object to its germ of spacetime. In this
abstract version both regions and their boundaries are mapped to
the category E in which we form the gluings. Isomorphisms there
which respect all boundary maps detect equality of bordisms.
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

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

/-- The functor `region` and the maps from each boundary component
describe representatives in E. For `detects`, suppose an isomorphism
in E commutes with the boundary maps over u : ∂M ≅ ∂N. There
must then exist an isomorphism M ≅ N in D inducing u. Only its
restriction to the boundary is prescribed. -/
structure Realization (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (componentFunctor :
    Component ⥤ E) where
  region : RegionIndex ⥤ E
  boundaryMaps : ∀ M : RegionIndex, ComponentMaps componentFunctor (boundaryFunctor.obj M) (region.obj M)
  natural : ∀ {M N : RegionIndex} (f : M ⟶ N),
    post componentFunctor (boundaryMaps M) (region.map f) = pull componentFunctor (boundaryFunctor.map f)
      (boundaryMaps N)
  detects : ∀ {M N : RegionIndex} (f : region.obj M ≅ region.obj N) (u : boundaryFunctor.obj M ⟶
    boundaryFunctor.obj N),
    post componentFunctor (boundaryMaps M) f.hom = pull componentFunctor u (boundaryMaps N) → ∃ g : M ⟶ N,
      boundaryFunctor.map g = u

namespace Realization

variable (regionData : Realization boundaryFunctor componentFunctor)

/-- The maps a into M represent the class x with all components
outgoing. The isomorphism in E allows a change of representative. -/
def RepresentsOutgoing (x : OutgoingIsoClass boundaryFunctor A) (a : ComponentMaps componentFunctor A M) :
    Prop :=
  ∃ (X : RegionIndex) (c : A ⟶ boundaryFunctor.obj X) (f : regionData.region.obj X ≅ M),
    present X c = x ∧ post componentFunctor (pull componentFunctor c (regionData.boundaryMaps X)) f.hom = a

theorem representsOutgoing_present (X : RegionIndex) (c : A ⟶ boundaryFunctor.obj X) :
    regionData.RepresentsOutgoing (present X c) (pull componentFunctor c (regionData.boundaryMaps X)) :=
  ⟨X,c,Iso.refl _,rfl,post_id _⟩

theorem exists_outgoingRepresentative (x : OutgoingIsoClass boundaryFunctor A) : ∃ (M : E)
    (a : ComponentMaps componentFunctor A M), regionData.RepresentsOutgoing x a := by
  obtain ⟨X,c,rfl⟩ := presentation x
  exact ⟨_,_,regionData.representsOutgoing_present X c⟩

variable {regionData} {x y : OutgoingIsoClass boundaryFunctor A} {a : ComponentMaps componentFunctor A M}

theorem RepresentsOutgoing.transport (h : regionData.RepresentsOutgoing x a) (f : M ≅ N) :
    regionData.RepresentsOutgoing x (post componentFunctor a f.hom) := by
  obtain ⟨X,c,g,rfl,rfl⟩ := h
  exact ⟨X,c,g ≪≫ f,rfl,post_comp _ _ _⟩

theorem RepresentsOutgoing.relabelBoundary (h : regionData.RepresentsOutgoing x a) (u : A ⟶ B)
    (b : ComponentMaps componentFunctor B M)
    (hu : pull componentFunctor u b = a) : regionData.RepresentsOutgoing (Outward.relabelBoundary u x) b := by
  obtain ⟨X,c,g,rfl,rfl⟩ := h
  refine ⟨X,inv u ≫ c,g,rfl,?_⟩
  rw [pull_comp, post_pull, ← hu, ← pull_comp, IsIso.inv_hom_id, pull_id]

theorem RepresentsOutgoing.eq (h : regionData.RepresentsOutgoing x a) (k : regionData.RepresentsOutgoing y a) :
    x = y := by
  obtain ⟨X,c,r,rfl,rfl⟩ := h
  obtain ⟨Y,d,s,rfl,he⟩ := k
  have hv : post componentFunctor (regionData.boundaryMaps X) (r.hom ≫ s.inv) = pull componentFunctor (inv c ≫
    d) (regionData.boundaryMaps Y) := by
    apply pull_injective componentFunctor c
    rw [← post_pull, post_comp, ← he, ← post_comp, Iso.hom_inv_id, post_id,
      ← pull_comp, IsIso.hom_inv_id_assoc]
  obtain ⟨f,hf⟩ := regionData.detects (r ≪≫ s.symm) _ hv
  exact present_eq.mpr ⟨f,by rw [hf, IsIso.hom_inv_id_assoc]⟩

end Realization

end Wormholes.Spatial.Germ.Outward
