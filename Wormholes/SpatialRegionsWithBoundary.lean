module

public import Wormholes.SpatialBordismBoundaryMaps

/-!
# The groupoid of regions with specified boundary maps

The index I lists the allowed regions. Each one determines a boundary
and maps from the germs of its components to the germ along the
region. Morphisms consist of an isomorphism of regions and an
isomorphism of boundaries commuting with these maps. Restriction
to the boundary and passage to germs are then functors.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h i

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]

/-- Allowed interiors and their boundary data, indexed by `I`. -/
structure OutgoingRegions (componentFunctor : Component ⥤ E) (I : Type i) where
  region : I → E
  boundary : I → Boundary.{w} Component
  boundaryMaps : ∀ x, ComponentMaps componentFunctor (boundary x) (region x)

namespace OutgoingRegions

variable {componentFunctor : Component ⥤ E} {I : Type i}

/-- An index for a region with the boundary and component maps given by P. -/
structure Item (P : OutgoingRegions.{w} componentFunctor I) where
  index : I

variable {P : OutgoingRegions.{w} componentFunctor I}

/-- An isomorphism of regions and an isomorphism of their boundaries
such that the square for each boundary component commutes. -/
structure Hom (x y : P.Item) where
  iso : P.region x.index ≅ P.region y.index
  boundaryIso : P.boundary x.index ⟶ P.boundary y.index
  compatible : post componentFunctor (P.boundaryMaps x.index) iso.hom = pull componentFunctor boundaryIso
    (P.boundaryMaps y.index)

namespace Hom

variable {x y z : P.Item}

theorem ext {f g : Hom x y} (hi : f.iso = g.iso) (hl : f.boundaryIso = g.boundaryIso) : f = g := by
  cases f
  cases g
  congr

def refl (x : P.Item) : Hom x x where
  iso := Iso.refl _
  boundaryIso := 𝟙 _
  compatible := (post_id _).trans (pull_id componentFunctor _).symm

def trans (f : Hom x y) (g : Hom y z) : Hom x z where
  iso := f.iso ≪≫ g.iso
  boundaryIso := f.boundaryIso ≫ g.boundaryIso
  compatible := by
    change post componentFunctor _ (f.iso.hom ≫ g.iso.hom) = _
    rw [post_comp, f.compatible, post_pull, g.compatible, pull_comp]

def symm (f : Hom x y) : Hom y x where
  iso := f.iso.symm
  boundaryIso := Groupoid.inv f.boundaryIso
  compatible := by
    apply pull_injective componentFunctor f.boundaryIso
    change pull componentFunctor f.boundaryIso (post componentFunctor _ f.iso.inv) = _
    rw [← post_pull, ← f.compatible, ← post_comp, Iso.hom_inv_id, post_id,
      ← pull_comp, Groupoid.comp_inv, pull_id]

end Hom

instance itemGroupoid : Groupoid P.Item where
  Hom := Hom
  id := Hom.refl
  comp := Hom.trans
  inv := Hom.symm
  id_comp f := Hom.ext (Iso.ext (Category.id_comp f.iso.hom)) (Category.id_comp f.boundaryIso)
  comp_id f := Hom.ext (Iso.ext (Category.comp_id f.iso.hom)) (Category.comp_id f.boundaryIso)
  assoc f g k := Hom.ext (Iso.ext (Category.assoc f.iso.hom g.iso.hom k.iso.hom))
    (Category.assoc f.boundaryIso g.boundaryIso k.boundaryIso)
  inv_comp f := Hom.ext (Iso.ext f.iso.inv_hom_id) (Groupoid.inv_comp f.boundaryIso)
  comp_inv f := Hom.ext (Iso.ext f.iso.hom_inv_id) (Groupoid.comp_inv f.boundaryIso)

variable (P)

/-- Restrict a catalogue arrow to its boundary relabeling. -/
def restriction : P.Item ⥤ Boundary.{w} Component where
  obj x := P.boundary x.index
  map f := f.boundaryIso
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Retain the underlying map of interiors. -/
def regionFunctor : P.Item ⥤ E where
  obj x := P.region x.index
  map f := f.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every compatible pair of maps already constitutes a catalogue arrow. -/
def realization : Realization P.restriction componentFunctor where
  region := P.regionFunctor
  boundaryMaps x := P.boundaryMaps x.index
  natural f := f.compatible
  detects f u h := ⟨⟨f, u, h⟩, rfl⟩

end OutgoingRegions

end Wormholes.Spatial.Germ.Outward
