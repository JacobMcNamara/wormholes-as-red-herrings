module

public import Wormholes.SourceGerm
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The map on points induced by a map of germs of spacetime

An open embedding that identifies distinguished subsets restricts
to a homeomorphism of those subsets. Hence restriction to the subsets
descends through localization at `shrink`. In particular an isomorphism
of germs induces a homeomorphism of the spatial slices.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}

def mapOnSubset (f : X ⟶ Y) : C(X.carrier, Y.carrier) :=
  ⟨fun x => ⟨f.arrow.base x.val, f.valid x.property⟩,
    (f.arrow.base.continuous.comp continuous_subtype_val).subtype_mk _⟩

def subsets (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) : sources.GermRep ⥤ TopCat.{u} where
  obj X := TopCat.of X.carrier
  map f := TopCat.ofHom (mapOnSubset f)
  map_id _ := TopCat.ext fun _ => rfl
  map_comp _ _ := TopCat.ext fun _ => rfl

theorem mapOnSubset_homeomorph (f : X ⟶ Y) (hf : shrink sources f) :
    IsHomeomorph (mapOnSubset f) := by
  have h : IsOpenEmbedding f.arrow.base.toFun :=
    .of_continuous_injective_isOpenMap f.arrow.base.continuous hf.1 f.arrow.base.etale.isOpenMap
  rw [isHomeomorph_iff_isEmbedding_surjective]
  constructor
  · exact (h.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ X.carrier))).codRestrict
      Y.carrier (fun x => f.valid x.property)
  · intro y
    obtain ⟨x,hx,e⟩ := hf.2 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem subsets_inverts (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    (shrink sources).IsInvertedBy (subsets sources) :=
  fun _ _ f hf => (TopCat.isIso_iff_isHomeomorph _).mpr (mapOnSubset_homeomorph f hf)

/-- The underlying topological space of a germ of spacetime. -/
def points (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    (shrink sources).Localization ⥤ TopCat.{u} :=
  Localization.Construction.lift (subsets sources) (subsets_inverts sources)

theorem points_fac (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    germs sources ⋙ points sources = subsets sources :=
  Localization.Construction.fac (subsets sources) (subsets_inverts sources)

theorem points_obj (X : sources.GermRep) : (points sources).obj ((germs sources).obj X) =
    TopCat.of X.carrier := rfl

theorem points_map (f : X ⟶ Y) :
    (points sources).map ((germs sources).map f) = (subsets sources).map f := by
  simpa only using! Functor.congr_hom (points_fac sources) f

def point (f : (germs sources).obj X ⟶ (germs sources).obj Y) : X.carrier → Y.carrier :=
  ((points sources).map f).hom

theorem point_continuous (f : (germs sources).obj X ⟶ (germs sources).obj Y) : Continuous (point f) :=
  ((points sources).map f).hom.continuous

@[simp] theorem point_map (f : X ⟶ Y) (x : X.carrier) :
    point ((germs sources).map f) x = ⟨f.arrow.base x.val, f.valid x.property⟩ := by
  unfold point
  rw [points_map]
  rfl

@[simp] theorem point_map_val (f : X ⟶ Y) (x : X.carrier) :
    (point ((germs sources).map f) x).val = f.arrow.base x.val := by
  rw [point_map]

@[simp] theorem point_id (x : X.carrier) : point (𝟙 ((germs sources).obj X)) x = x := by
  unfold point
  rw [(points sources).map_id]
  rfl

@[simp] theorem point_comp (f : (germs sources).obj X ⟶ (germs sources).obj Y)
    (g : (germs sources).obj Y ⟶ (germs sources).obj Z) (x : X.carrier) :
    point (f ≫ g) x = point g (point f x) := by
  unfold point
  rw [Functor.map_comp]
  rfl

theorem point_of_rep (f : (germs sources).obj X ⟶ (germs sources).obj Y) (s : T ⟶ X) (g : T ⟶ Y)
    (h : (germs sources).map s ≫ f = (germs sources).map g) (x : T.carrier) :
    point f ⟨s.arrow.base x.val,s.valid x.property⟩ = ⟨g.arrow.base x.val,g.valid x.property⟩ := by
  simpa only [point_comp,point_map] using congrArg (fun k => point k x) h

/-- An isomorphism of germs identifies the subsets homeomorphically. -/
def homeomorph (i : (germs sources).obj X ≅ (germs sources).obj Y) : X.carrier ≃ₜ Y.carrier :=
  TopCat.homeoOfIso ((points sources).mapIso i)

@[simp] theorem homeomorph_apply (i : (germs sources).obj X ≅ (germs sources).obj Y) (x : X.carrier) :
    homeomorph i x = point i.hom x := rfl

@[simp] theorem homeomorph_symm_apply (i : (germs sources).obj X ≅ (germs sources).obj Y) (y : Y.carrier) :
    (homeomorph i).symm y = point i.inv y := rfl

end Wormholes.Source.SmoothStack.GermRep
