module

public import Wormholes.SpatialOutwardEnds

/-!
# Separating the incoming and outgoing boundary components

An object records a region M, two spatial manifolds A and B and
an identification B ⊔ A^∨ ≅ ∂M. An isomorphism carries all three
objects to their counterparts and commutes with the boundary
identification. Restricting to A and to B gives two functors.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair_comp pair_id)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]

structure Split (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component) where
  region : RegionIndex
  input : Boundary.{w} Component
  output : Boundary.{w} Component
  boundaryIso : output.sum (hermitianData.dual input) ⟶ boundaryFunctor.obj region

namespace Split

variable {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData :
  Boundary.HermitianData Component}

structure Change (p q : Split boundaryFunctor hermitianData) where
  region : p.region ⟶ q.region
  input : p.input ⟶ q.input
  output : p.output ⟶ q.output
  comm : p.boundaryIso ≫ boundaryFunctor.map region = paired output (hermitianData.inverseDualIso input) ≫
    q.boundaryIso

namespace Change

variable {p q r : Split boundaryFunctor hermitianData}

theorem ext {f g : Change p q} (hb : f.region = g.region) (hi : f.input = g.input)
    (ho : f.output = g.output) : f = g := by
  cases f
  cases g
  congr

def refl (p : Split boundaryFunctor hermitianData) : Change p p where
  region := 𝟙 p.region
  input := 𝟙 p.input
  output := 𝟙 p.output
  comm := by rw [boundaryFunctor.map_id, dual_id, paired, pair_id, Category.comp_id, Category.id_comp]

def trans (f : Change p q) (g : Change q r) : Change p r where
  region := f.region ≫ g.region
  input := f.input ≫ g.input
  output := f.output ≫ g.output
  comm := by
    rw [boundaryFunctor.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm,
      ← Category.assoc, pair_comp, dual_comp]

def symm (f : Change p q) : Change q p where
  region := Groupoid.inv f.region
  input := Groupoid.inv f.input
  output := Groupoid.inv f.output
  comm := by
    apply (cancel_epi (paired f.output (hermitianData.inverseDualIso f.input))).mp
    rw [← Category.assoc, ← f.comm, Category.assoc, ← boundaryFunctor.map_comp,
      Groupoid.comp_inv, boundaryFunctor.map_id, Category.comp_id, ← Category.assoc,
      pair_comp, ← dual_comp, Groupoid.comp_inv, Groupoid.comp_inv, dual_id,
      pair_id, Category.id_comp]

end Change

instance splitGroupoid : Groupoid (Split boundaryFunctor hermitianData) where
  Hom := Change
  id := Change.refl
  comp := Change.trans
  inv := Change.symm
  id_comp f := Change.ext (Category.id_comp f.region) (Category.id_comp f.input)
    (Category.id_comp f.output)
  comp_id f := Change.ext (Category.comp_id f.region) (Category.comp_id f.input)
    (Category.comp_id f.output)
  assoc f g h := Change.ext (Category.assoc f.region g.region h.region)
    (Category.assoc f.input g.input h.input) (Category.assoc f.output g.output h.output)
  inv_comp f := Change.ext (Groupoid.inv_comp f.region) (Groupoid.inv_comp f.input)
    (Groupoid.inv_comp f.output)
  comp_inv f := Change.ext (Groupoid.comp_inv f.region) (Groupoid.comp_inv f.input)
    (Groupoid.comp_inv f.output)

variable (boundaryFunctor hermitianData)

def incoming : Split boundaryFunctor hermitianData ⥤ Boundary.{w} Component where
  obj p := p.input
  map f := f.input
  map_id _ := rfl
  map_comp _ _ := rfl

def outgoing : Split boundaryFunctor hermitianData ⥤ Boundary.{w} Component where
  obj p := p.output
  map f := f.output
  map_id _ := rfl
  map_comp _ _ := rfl

end Split

end Wormholes.Spatial.Germ.Outward
