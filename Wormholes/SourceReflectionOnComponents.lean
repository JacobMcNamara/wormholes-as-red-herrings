module

public import Wormholes.SourceReflectionSquare
public import Wormholes.SourceSliceReflection
public import Wormholes.SourceGermRho
public import Wormholes.SourceGermImage
public import Wormholes.SpatialBoundaryInduction

/-!
# Involutivity on the product and on its spatial components

The restriction of a reflection to each connected component of the
slice at time zero represents ρ_B. We test ρ_{B̄^∨} ∘ ρ_B = id_B
on these components, then use time translations to deduce the
identity on the entire product with time translations. This includes B = ∅.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial
universe u v h v' u' b z k w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

local notation "germOf" => Functor.obj (germs sources)

theorem mono_of_injective_point {X Y : sources.GermRep} (hc : IsCompact X.carrier)
    (f : germOf X ⟶ germOf Y) (hf : Function.Injective (point f)) : Mono f := by
  obtain ⟨S,s,hs,g,hg,e⟩ := embedding_representative hc f hf
  let _ := shrink_iso s hs
  let _ := mono_of_injective g hg
  let _ := map_mono g
  rw [(IsIso.eq_inv_comp _).mpr e]
  infer_instance

namespace Bordism.CylinderModel

variable {Component : Type z} [Groupoid.{k} Component] {sliceFunctor : Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}

theorem origin_mono (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) (i : B.Index) :
    Mono (cylinderModel.origin i) := by
  apply mono_of_injective_point (boundaryComponents sliceFunctor B i).compact
  intro x y h
  unfold origin at h
  erw [point_comp, point_comp] at h
  exact cylinderModel.boundaryUnion.leg_injective i ((homeomorph
    cylinderModel.zeroSliceIdentification).injective h)

end Bordism.CylinderModel

namespace Slice.Domain.Reflection

open Bordism
variable {D : Domain conjugation boundaryModel} (R : D.Reflection) {B : Boundary.{w} D.AdmissibleSlice}

theorem rhoGerm_eq (X : D.AdmissibleSlice) :
    rhoGerm conjugation R.data R.eb R.et X = (R.germ X).hom := by
  change (R.germ X).hom ≫ 𝟙 _ ≫ 𝟙 _ = (R.germ X).hom
  rw [Category.id_comp, Category.comp_id]

private theorem involutive_at_iff {Component : Type z} [Category.{k} Component]
    (F : Component ⥤ Component) (e : F ⋙ F = 𝟭 Component) {X Y : Component} (m : X ⟶ Y) [Mono m]
    (r : X ⟶ F.obj X) (s : Y ⟶ F.obj Y) (h : m ≫ s = r ≫ F.map m) :
    r ≫ F.map r = eqToHom (Functor.congr_obj e X).symm ↔
      m ≫ s ≫ F.map s = m ≫ eqToHom (Functor.congr_obj e Y).symm := by
  have hm : Mono (F.map (F.map m)) := by
    change Mono ((F ⋙ F).map m)
    rw [e]
    exact inferInstanceAs (Mono m)
  have hn : m ≫ eqToHom (Functor.congr_obj e Y).symm =
      eqToHom (Functor.congr_obj e X).symm ≫ F.map (F.map m) := by
    simpa only [eqToHom_app, Functor.comp_map, Functor.id_map] using
      (eqToHom e.symm).naturality m
  rw [← Category.assoc m s, h, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    ← Category.assoc r, hn, cancel_mono]

theorem cylinderModel_iff (cylinderModel : CylinderModel D.inclusion B SpatialFactor)
    (j : cylinderModel.translations.Reflect conjugation)
    (hj : cylinderModel.Hermitian conjugation R.data R.eb R.et j) :
    j.Involutive ↔ ∀ i : B.Index, R.InvolutiveAt (B.piece i) := by
  rw [j.involutive_iff_zeroSlice]
  have k (i : B.Index) := (cylinderModel.hermitian_iff conjugation R.data R.eb R.et j).mp hj i
  have leg (i : B.Index) :
      R.InvolutiveAt (B.piece i) ↔
        cylinderModel.origin i ≫ j.zeroSlice.hom ≫ conjugation.germBar.map j.zeroSlice.hom =
          cylinderModel.origin i ≫ eqToHom (Functor.congr_obj conjugation.germBar_square
            (germOf cylinderModel.translations.zeroSlice)).symm := by
    have := cylinderModel.origin_mono i
    apply involutive_at_iff conjugation.germBar conjugation.germBar_square (cylinderModel.origin i)
      (R.germ (B.piece i)).hom j.zeroSlice.hom
    rw [← R.rhoGerm_eq]
    exact k i
  constructor
  · intro h i
    exact (leg i).mpr (congrArg (cylinderModel.origin i ≫ ·) h)
  · intro h
    apply (cancel_epi cylinderModel.zeroSliceIdentification.hom).mp
    apply cylinderModel.boundaryUnion.ext
    intro i
    rw [← Category.assoc (cylinderModel.boundaryUnion.leg i)
      cylinderModel.zeroSliceIdentification.hom, ← Category.assoc (cylinderModel.boundaryUnion.leg i)
      cylinderModel.zeroSliceIdentification.hom]
    exact (leg i).mp (h i)

theorem singleton_iff (X : D.AdmissibleSlice)
    (cylinderModel : CylinderModel D.inclusion (Boundary.singleton.{w} X) SpatialFactor)
      (j : cylinderModel.translations.Reflect conjugation)
    (hj : cylinderModel.Hermitian conjugation R.data R.eb R.et j) :
    j.Involutive ↔ R.InvolutiveAt X :=
  (R.cylinderModel_iff cylinderModel j hj).trans ⟨fun h => h PUnit.unit, fun h _ => h⟩

end Slice.Domain.Reflection
end Wormholes.Source.SmoothStack.GermRep
