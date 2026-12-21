module

public import Wormholes.SpatialGluingAndUnion
public import Wormholes.SpatialBoundaryInduction
public import Wormholes.GermCylinderPushout
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Gluing two finite cylinders

The common boundary is identified by a homeomorphism of spatial
manifolds. Translate the second cylinder by the parameter of the first
and compare the initial and final boundary maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory Cylinder ComponentMaps

universe w u v k

variable {Component : Type u} [Groupoid.{v} Component] (F : Component ⥤ TopCat.{k}) (X : Component)
  {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

def cylinderIn (hs : 0 < s) :
    ComponentMaps F (Boundary.singleton.{w} X) (TopCat.of (CylinderSpace s (F.obj X))) :=
  fun _ => TopCat.ofHom ⟨cylinderStart hs,continuous_cylinderStart hs⟩

def cylinderOut (hs : 0 < s) :
    ComponentMaps F (Boundary.singleton.{w} X) (TopCat.of (CylinderSpace s (F.obj X))) :=
  fun _ => TopCat.ofHom ⟨cylinderEnd hs,continuous_cylinderEnd hs⟩

def cylinderCone (hs : 0 < s) (ht : 0 < t) :
    BoundaryPushout (cylinderOut.{w} F X hs) (cylinderIn F X ht) where
  apex := TopCat.of (CylinderSpace (s+t) (F.obj X))
  leftMap := TopCat.ofHom ⟨cylinderLeft s ht,continuous_cylinderLeft s ht⟩
  rightMap := TopCat.ofHom ⟨cylinderRight hs t (Homeomorph.refl (F.obj X)),
    continuous_cylinderRight hs t (Homeomorph.refl (F.obj X))⟩
  match_ends := by
    funext i
    exact TopCat.ext (cylinder_commonBoundary hs ht (Homeomorph.refl (F.obj X)))
  universal := by
    intro T f g h
    have he : ∀ x : F.obj X, f.hom (cylinderEnd hs x) = g.hom (cylinderStart ht x) :=
      fun x => ConcreteCategory.congr_hom (congrFun h PUnit.unit) x
    obtain ⟨z,hz,hu⟩ := cylinder_pushout hs ht (Homeomorph.refl (F.obj X)) f.hom g.hom he
    refine ⟨TopCat.ofHom z, ⟨TopCat.ext hz.1,TopCat.ext hz.2⟩, ?_⟩
    intro q hq
    exact TopCat.hom_ext (hu q.hom ⟨ConcreteCategory.congr_hom hq.1,
      ConcreteCategory.congr_hom hq.2⟩)

theorem cylinderCone_in :
    post F (cylinderIn.{w} F X hs) (cylinderCone.{w} F X hs ht).leftMap =
      cylinderIn F X (add_pos hs ht) := rfl

theorem cylinderCone_out :
    post F (cylinderOut.{w} F X ht) (cylinderCone.{w} F X hs ht).rightMap =
      cylinderOut F X (add_pos hs ht) := rfl

end Wormholes.Spatial.Germ.Outward
