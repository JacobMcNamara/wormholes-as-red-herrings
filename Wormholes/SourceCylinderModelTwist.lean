module

public import Wormholes.SourceCylinderModelAtZero
public import Wormholes.SourceGermSupertraceRelabel

/-!
# Transport of a boundary automorphism to the time-slice at time zero
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

def act (u : B ⟶ B) : germOf cylinderModel.translations.zeroSlice ⟶
    germOf cylinderModel.translations.zeroSlice :=
  cylinderModel.zeroSliceMap (ComponentMaps.pull (componentGerm) u cylinderModel.origin)

theorem origin_act (u : B ⟶ B) :
    post (componentGerm) cylinderModel.origin (cylinderModel.act u) = ComponentMaps.pull (componentGerm) u
      cylinderModel.origin :=
  (cylinderModel.origin_post _).trans (cylinderModel.boundaryMaps_zeroSliceMap _)

theorem origin_ext {f g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
    (h : post (componentGerm) cylinderModel.origin f = post (componentGerm) cylinderModel.origin g) : f = g := by
  apply (cancel_epi cylinderModel.zeroSliceIdentification.hom).mp
  rw [← cylinderModel.desc_boundaryMaps,← cylinderModel.desc_boundaryMaps]
  rw [cylinderModel.origin_post,cylinderModel.origin_post] at h
  rw [h]

theorem act_id : cylinderModel.act (𝟙 B) = 𝟙 _ := by
  apply cylinderModel.origin_ext
  rw [cylinderModel.origin_act,pull_id,post_id]

theorem act_comp (u v : B ⟶ B) : cylinderModel.act (u ≫ v) = cylinderModel.act u ≫ cylinderModel.act v := by
  apply cylinderModel.origin_ext
  rw [cylinderModel.origin_act,pull_comp,post_comp,cylinderModel.origin_act,post_pull,cylinderModel.origin_act]

def actionIso (u : B ⟶ B) : germOf cylinderModel.translations.zeroSlice ≅ germOf
    cylinderModel.translations.zeroSlice where
  hom := cylinderModel.act u
  inv := cylinderModel.act (Groupoid.inv u)
  hom_inv_id := by rw [← cylinderModel.act_comp,Groupoid.comp_inv,cylinderModel.act_id]
  inv_hom_id := by rw [← cylinderModel.act_comp,Groupoid.inv_comp,cylinderModel.act_id]

theorem desc_pull (u : B ⟶ B) (f : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) :
    cylinderModel.boundaryUnion.desc (ComponentMaps.pull (componentGerm) u (cylinderModel.boundaryMaps f)) =
      cylinderModel.zeroSliceIdentification.hom ≫ cylinderModel.act u ≫ f := by
  have h : ComponentMaps.pull (componentGerm) u (cylinderModel.boundaryMaps f) = cylinderModel.boundaryMaps
    (cylinderModel.act u ≫ f) := by
    rw [← cylinderModel.origin_post,← cylinderModel.origin_post,post_comp,cylinderModel.origin_act,post_pull]
  rw [h,cylinderModel.desc_boundaryMaps]

def sliceTwist (hermitianData : Boundary.HermitianData Component) : germOf cylinderModel.translations.zeroSlice
    ≅ germOf cylinderModel.translations.zeroSlice :=
  cylinderModel.actionIso (Boundary.twist hermitianData.twistIso B)

theorem sliceTwist_square (hermitianData : Boundary.HermitianData Component) (r : hermitianData.HermitianLaws) :
    (cylinderModel.sliceTwist hermitianData).hom ≫ (cylinderModel.sliceTwist hermitianData).hom = 𝟙 _ := by
  let u := Boundary.twist hermitianData.twistIso B
  change cylinderModel.act u ≫ cylinderModel.act u = _
  have he : u ≫ u = 𝟙 B := Boundary.twist_invol hermitianData.twistIso (fun i => Iso.ext (r.square i)) B
  rw [← cylinderModel.act_comp,he,cylinderModel.act_id]

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep
