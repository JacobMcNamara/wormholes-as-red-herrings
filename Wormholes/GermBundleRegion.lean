module

public import Wormholes.GermLocalAction
public import Wormholes.GermXStructure
public import Wormholes.GermRegionImage

/-!
# Compact regions with 𝓧-structure and a discrete principal G-bundle

In this example we add a principal G-bundle to the set-valued
𝓧-structure. The group G here is discrete. `LocalSystem` presents
the bundle in local trivializations. A morphism consists of a germ
of an 𝓧-preserving local diffeomorphism on the base and an equivariant
bundle map over it. `gauge` specifies the map on fibers in these
coordinates. `existsUnique_mapTotal` gives the equivalent description
by a continuous map of total spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set CategoryTheory
universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G]

structure RegionWithBundle (action : Action admissibility sheaves) (G : Type t) [Group G] where
  base : StructuredRegion action
  bundle : LocalSystem G base.region.carrier

namespace RegionWithBundle

variable {A B C D : RegionWithBundle action G}

abbrev support (A : RegionWithBundle action G) := A.base.region.carrier

structure Hom (A B : RegionWithBundle action G) where
  down : A.base ⟶ B.base
  gauge : A.support → G
  valid : A.bundle.Intertwines B.bundle (Region.point down.val) gauge

@[ext] theorem Hom.ext {f g : Hom A B} (hd : f.down = g.down)
    (he : ∀ x, f.gauge x = g.gauge x) : f = g := by
  cases f
  cases g
  congr
  exact funext he

def ident (A : RegionWithBundle action G) : Hom A A where
  down := 𝟙 A.base
  gauge _ := 1
  valid := by
    have h : Region.point (𝟙 A.base.region) = id := funext Region.point_id
    rw [StructuredRegion.id_val,h]
    exact A.bundle.identity

def compose (f : Hom A B) (g : Hom B C) : Hom A C where
  down := f.down ≫ g.down
  gauge x := g.gauge (Region.point f.down.val x) * f.gauge x
  valid := by
    have h : Region.point (f.down ≫ g.down).val =
        Region.point g.down.val ∘ Region.point f.down.val :=
      funext (Region.point_comp _ _)
    rw [h]
    exact f.valid.comp g.valid (Region.point_continuous _)

instance category (action : Action admissibility sheaves) (G : Type t) [Group G] :
    Category (RegionWithBundle action G) where
  Hom := Hom
  id := ident
  comp := compose
  id_comp f := Hom.ext (Category.id_comp f.down) (by
    intro x
    change f.gauge (Region.point (𝟙 _ ) x) * 1 = _
    rw [Region.point_id,mul_one])
  comp_id f := Hom.ext (Category.comp_id f.down) (fun _ => one_mul _)
  assoc f g k := Hom.ext (Category.assoc f.down g.down k.down) (by
    intro x
    simp only [compose,StructuredRegion.comp_val,Region.point_comp,mul_assoc])

@[simp] theorem id_down (A : RegionWithBundle action G) : (𝟙 A : A ⟶ A).down = 𝟙 A.base := rfl
@[simp] theorem id_gauge (A : RegionWithBundle action G) (x : A.support) : (𝟙 A : A ⟶ A).gauge x = 1 := rfl
@[simp] theorem comp_down (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).down = f.down ≫ g.down := rfl
@[simp] theorem comp_gauge (f : A ⟶ B) (g : B ⟶ C) (x : A.support) :
    (f ≫ g).gauge x = g.gauge (Region.point f.down.val x) * f.gauge x := rfl

theorem hom_ext {f g : A ⟶ B} (hd : f.down = g.down) (he : ∀ x, f.gauge x = g.gauge x) :
    f = g := Hom.ext hd he

def forget (action : Action admissibility sheaves) (G : Type t) [Group G] : RegionWithBundle action G ⥤
    StructuredRegion action where
  obj := base
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

end RegionWithBundle

end Wormholes.Spatial.Germ
