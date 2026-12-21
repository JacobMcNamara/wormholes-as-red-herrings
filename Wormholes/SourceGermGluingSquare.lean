module

public import Wormholes.SourceDescentSquare
public import Wormholes.SourceGermChart
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing square for the images in a common 𝓧-manifold

An injective 𝓧-preserving local diffeomorphism identifies the
germ along a subset with the germ along its image. These
identifications respect composition, so the gluing square for
the images gives one for the original maps of germs.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {S X Y T : sources.GermRep} {K L : Set T.ambient.base.space}

/-- Use the same ambient 𝓧-manifold map with just its subset image as target. -/
def toImage (f : X ⟶ T) (e : f.arrow.base.toFun '' X.carrier = K) :
    X ⟶ onSet T.ambient K :=
  ⟨f.arrow, fun x hx => (show f.arrow.base x ∈ K by rw [← e]; exact ⟨x,hx,rfl⟩)⟩

theorem toImage_shrink (f : X ⟶ T) (hf : Function.Injective f.arrow.base.toFun)
    (e : f.arrow.base.toFun '' X.carrier = K) : shrink sources (toImage f e) :=
  ⟨hf,e.symm.subset⟩

def imageIso (f : X ⟶ T) (hf : Function.Injective f.arrow.base.toFun)
    (e : f.arrow.base.toFun '' X.carrier = K) :
    (germs sources).obj X ≅ (germs sources).obj (onSet T.ambient K) :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (toImage_shrink f hf e)

theorem imageIso_sub (a : X ⟶ Y) (f : X ⟶ T) (g : Y ⟶ T) (h : f = a ≫ g)
    (hf : Function.Injective f.arrow.base.toFun) (hg : Function.Injective g.arrow.base.toFun)
    (ek : f.arrow.base.toFun '' X.carrier = K) (el : g.arrow.base.toFun '' Y.carrier = L)
    (k : K ⊆ L) :
    (imageIso f hf ek).hom ≫ sub T.ambient k = (germs sources).map a ≫ (imageIso g hg el).hom := by
  change (germs sources).map (toImage f ek) ≫ (germs sources).map (enlarge T.ambient k) =
    (germs sources).map a ≫ (germs sources).map (toImage g el)
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  change f.arrow ≫ 𝟙 T.ambient = a.arrow ≫ g.arrow
  rw [Category.comp_id,h,comp_arrow]

/-- Transfer a gluing square from the ambient 𝓧-manifold using
the identifications on the common boundary and the two pieces. -/
theorem gluingSquare_of_images (p : S ⟶ X) (q : S ⟶ Y) (i : X ⟶ T) (j : Y ⟶ T)
    (e : p ≫ i = q ≫ j)
    (hi : Function.Injective i.arrow.base.toFun) (hj : Function.Injective j.arrow.base.toFun)
    (hp : Function.Injective p.arrow.base.toFun)
    (hk : i.arrow.base.toFun '' X.carrier = K) (hl : j.arrow.base.toFun '' Y.carrier = L)
    (hu : T.carrier = K ∪ L) (hd : (p ≫ i).arrow.base.toFun '' S.carrier = K ∩ L)
    (po : descentLevel.Square (sub T.ambient (inter_subset_left : K ∩ L ⊆ K))
      (sub T.ambient (inter_subset_right : K ∩ L ⊆ L))
      (sub T.ambient (subset_union_left : K ⊆ K ∪ L))
      (sub T.ambient (subset_union_right : L ⊆ K ∪ L))) :
    descentLevel.Square ((germs sources).map p) ((germs sources).map q) ((germs sources).map i)
      ((germs sources).map j) := by
  have hs : Function.Injective (p ≫ i).arrow.base.toFun := hi.comp hp
  have ht : Function.Injective (𝟙 T : T ⟶ T).arrow.base.toFun := Function.injective_id
  have he : (𝟙 T : T ⟶ T).arrow.base.toFun '' T.carrier = K ∪ L :=
    (image_id T.carrier).trans hu
  exact po.of_iso' (imageIso (p ≫ i) hs hd) (imageIso i hi hk) (imageIso j hj hl)
    (imageIso (𝟙 T) ht he)
    (imageIso_sub p _ i rfl hs hi hd hk inter_subset_left)
    (imageIso_sub q _ j e hs hj hd hl inter_subset_right)
    (imageIso_sub i i _ (Category.comp_id i).symm hi ht hk he subset_union_left)
    (imageIso_sub j j _ (Category.comp_id j).symm hj ht hl he subset_union_right)

end Wormholes.Source.SmoothStack.GermRep
