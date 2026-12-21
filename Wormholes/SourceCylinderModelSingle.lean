module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SpatialBoundaryInduction

/-!
# The boundary identification for a single component at time zero

The universal property of the one-component family identifies its
sole leg with an isomorphism. The two ends of a positive cylinder region detect
the corresponding sides on every component of the product.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism.CylinderModel

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {B : Boundary.{w} Component}

local notation "germOf" => Functor.obj (germs sources)

private theorem carries_of_omits {X Y Z : sources.GermRep} {f : germOf X ⟶ germOf Y} {g : germOf Y ⟶ germOf Z}
    {s : Set X.ambient.base.space} {t : Set Y.ambient.base.space}
    (hg : OmitsSide g t) (h : OmitsSide (f ≫ g) s) : CarriesSide f s t := by
  have hc : CarriesSide g tᶜ Z.carrier := hg
  have he : CarriesSide f sᶜ tᶜ := hc.cancel_right h
  simpa only [compl_compl] using he.compl

theorem origin_future (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) (i : B.Index) :
    CarriesSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := cylinderModel₁.translations.zeroSlice)
      (cylinderModel₁.origin i) (boundaryComponents sliceFunctor B i).sides.future
        (cylinderModel₁.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future) := by
  apply carries_of_omits (cylinderModel₁.translations.finish_omits one_pos)
  unfold origin
  erw [Category.assoc]
  exact cylinderModel₁.boundaryMaps_outgoing (cylinderModel₁.translations.finish_omits one_pos) i

theorem origin_past (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) (i : B.Index) :
    CarriesSide (S := (boundaryComponents sliceFunctor B i).germRep) (X := cylinderModel₁.translations.zeroSlice)
      (cylinderModel₁.origin i) (boundaryComponents sliceFunctor B i).sides.past
        (cylinderModel₁.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).past) := by
  apply carries_of_omits (cylinderModel₁.translations.start_omits one_pos)
  unfold origin
  erw [Category.assoc]
  exact cylinderModel₁.boundaryMaps_incoming (cylinderModel₁.translations.start_omits one_pos) i

variable {i : Component} (cylinderModel₂ : CylinderModel sliceFunctor (Boundary.singleton.{w} i) SpatialFactor)

def singleLeg : germOf (sliceFunctor.obj i).germRep ≅ germOf cylinderModel₂.boundaryUnion.apex.germRep where
  hom := cylinderModel₂.boundaryUnion.leg PUnit.unit
  inv := cylinderModel₂.boundaryUnion.desc (fun _ => 𝟙 (germOf (sliceFunctor.obj i).germRep))
  hom_inv_id := cylinderModel₂.boundaryUnion.leg_desc _ PUnit.unit
  inv_hom_id := by
    apply cylinderModel₂.boundaryUnion.ext
    intro j
    cases j
    erw [← Category.assoc, cylinderModel₂.boundaryUnion.leg_desc, Category.id_comp, Category.comp_id]

def single : germOf (sliceFunctor.obj i).germRep ≅ germOf cylinderModel₂.translations.zeroSlice :=
  cylinderModel₂.singleLeg ≪≫ cylinderModel₂.zeroSliceIdentification

theorem single_hom : cylinderModel₂.single.hom = cylinderModel₂.origin PUnit.unit := rfl

theorem single_future :
    CarriesSide cylinderModel₂.single.hom (sliceFunctor.obj i).sides.future
      (cylinderModel₂.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future) :=
  cylinderModel₂.origin_future PUnit.unit

theorem single_past :
    CarriesSide cylinderModel₂.single.hom (sliceFunctor.obj i).sides.past
      (cylinderModel₂.translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).past) :=
  cylinderModel₂.origin_past PUnit.unit

end Wormholes.Source.SmoothStack.GermRep.Bordism.CylinderModel
