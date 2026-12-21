module

public import Wormholes.GermCooriented
public import Wormholes.GermRegionSmooth

/-!
# Cooriented slices as compact regions

The entire smooth ambient germ is retained. Equality of the resulting
region maps is precisely equality near each point of the slice. Reversing
the coorientation changes the ambient index. The two indexed regions
are canonically identified by the identity map of the ambient space.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.CoorientedSlice

open Filter CategoryTheory
open scoped Topology

universe u
variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {A B C : CoorientedSlice.{u} smoothModel}

def region (A : CoorientedSlice.{u} smoothModel) :
    Region (Rule.smooth smoothModel (fun X : CoorientedSlice.{u} smoothModel => X.space)) :=
  ⟨A, A.slice, A.compact⟩

def regionMap (f : A ⟶ B) : A.region ⟶ B.region :=
  (Region.ofSmooth (A := A.region) (B := B.region) f.property.1.choose
    f.property.1.choose_spec.2).hom

theorem regionMap_eq (f : A ⟶ B) (p : Map A.slice B.slice) (h : Arrow.mk p = f.val)
    (hp : Map.Smooth smoothModel smoothModel p) :
    regionMap f = (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom := by
  apply Region.mk_eq.mpr
  intro x hx
  have he := Arrow.mk_eq.mp (f.property.1.choose_spec.1.trans h.symm)
  filter_upwards [he x hx] with y hy
  exact congrArg some hy

def toRegion (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :
    CoorientedSlice.{u} smoothModel ⥤ Region (Rule.smooth smoothModel (fun X :
      CoorientedSlice.{u} smoothModel => X.space)) where
  obj := region
  map := regionMap
  map_id A := by
    rw [regionMap_eq (𝟙 A) (Map.refl A.slice) rfl (Map.smooth_refl smoothModel A.slice)]
    rfl
  map_comp {A B C} f g := by
    obtain ⟨p, ep, hp⟩ := f.property.1
    obtain ⟨q, eq, hq⟩ := g.property.1
    have e : Arrow.mk (p.trans q) = (f ≫ g).val :=
      congrArg₂ Arrow.trans ep eq
    rw [regionMap_eq (f ≫ g) _ e (hp.trans hq), regionMap_eq f p ep hp, regionMap_eq g q eq hq]
    rfl

theorem toRegion_map (f : A ⟶ B) (p : Map A.slice B.slice) (h : Arrow.mk p = f.val)
    (hp : Map.Smooth smoothModel smoothModel p) :
    (toRegion smoothModel).map f = (Region.ofSmooth (A := A.region) (B := B.region) p hp).hom :=
  regionMap_eq f p h hp

instance toRegion_faithful (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :
    (toRegion.{u} smoothModel).Faithful where
  map_injective {A B f g} h := by
    obtain ⟨p, ep, hp⟩ := f.property.1
    obtain ⟨q, eq, hq⟩ := g.property.1
    rw [toRegion_map f p ep hp, toRegion_map g q eq hq] at h
    apply Subtype.ext
    rw [← ep, ← eq, Arrow.mk_eq]
    intro x hx
    filter_upwards [Region.mk_eq.mp h x hx] with y hy
    exact Option.some.inj hy

def toRegion_dual (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :
    dual.{u} smoothModel ⋙ toRegion smoothModel ≅ toRegion smoothModel :=
  NatIso.ofComponents (fun A =>
    Region.ofSmooth (A := ((dual smoothModel).obj A).region) (B := A.region)
      (Map.refl A.slice) (Map.smooth_refl smoothModel A.slice)) (by
        intro A B f
        obtain ⟨p, ep, hp⟩ := f.property.1
        rw [Functor.comp_map, toRegion_map f p ep hp, toRegion_map ((dual smoothModel).map f) p ep hp]
        rfl)

theorem toRegion_dual_twice (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
    (A : CoorientedSlice.{u} smoothModel) :
    (toRegion_dual smoothModel).hom.app ((dual smoothModel).obj A) ≫ (toRegion_dual smoothModel).hom.app A =
      (toRegion smoothModel).map (eqToHom (Functor.congr_obj (dual_involutive smoothModel) A)) :=
  ((toRegion smoothModel).map_id A).symm

end Wormholes.Spatial.Germ.CoorientedSlice
