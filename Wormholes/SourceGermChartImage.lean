module

public import Wormholes.SourceGermChart
public import Wormholes.SourceGermInjective
public import Wormholes.SourceGermSplit

/-!
# Images under a representative of a map of germs of spacetime

The ambient map of a chart acts on any subset contained in its open
domain. If it is injective, this identifies the germ along that subset
with the germ along its image, compatibly with all inclusions.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Chart

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {M : sources.XManifold} {K L N :
    Set M.base.space}
  {X : sources.GermRep} (p : Chart M K X)

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

def imageSet (L : Set M.base.space) : Set X.ambient.base.space :=
  p.app.base.toFun '' {x : p.dom | x.val ∈ L}

theorem imageSet_mono (h : L ⊆ N) : p.imageSet L ⊆ p.imageSet N :=
  image_mono fun _ hx => h hx

theorem imageSet_subset : p.imageSet K ⊆ X.carrier := by
  rintro _ ⟨x,hx,rfl⟩
  exact p.valid x hx

theorem imageSet_compact (h : L ⊆ p.dom) (hL : IsCompact L) : IsCompact (p.imageSet L) :=
  (compact_of_shrink _ ((onSet M L).incl_shrink p.dom h) hL).image p.app.base.continuous

def imageChart (h : L ⊆ p.dom) : Chart M L (onSet X.ambient (p.imageSet L)) :=
  ⟨p.dom,h,p.app,fun x hx => ⟨x,hx,rfl⟩⟩

theorem imageChart_shrink (hi : Function.Injective p.app.base.toFun) (h : L ⊆ p.dom) :
    shrink sources (p.imageChart h).leg :=
  ⟨hi,fun _ hx => hx⟩

def imageIso (hi : Function.Injective p.app.base.toFun) (h : L ⊆ p.dom) :
    germOf (onSet M L) ≅ germOf (onSet X.ambient (p.imageSet L)) :=
  (Localization.isoOfHom germFunctor (shrink sources) _ ((onSet M L).incl_shrink p.dom h)).symm ≪≫
    Localization.isoOfHom germFunctor (shrink sources) _ (p.imageChart_shrink hi h)

theorem imageIso_hom (hi : Function.Injective p.app.base.toFun) (h : L ⊆ p.dom) :
    (p.imageIso hi h).hom = (p.imageChart h).germ := rfl

@[reassoc] theorem imageIso_sub (hi : Function.Injective p.app.base.toFun)
    (e : L ⊆ N) (h : N ⊆ p.dom) :
    (p.imageIso hi (e.trans h)).hom ≫ sub X.ambient (p.imageSet_mono e) =
      sub M e ≫ (p.imageIso hi h).hom := by
  let _ := shrink_iso _ ((onSet M L).incl_shrink p.dom (e.trans h))
  apply (cancel_epi ((germFunctor).map ((onSet M L).incl p.dom))).mp
  rw [imageIso_hom, imageIso_hom]
  erw [← Category.assoc, incl_germ, sub, sub, ← Category.assoc _ ((germFunctor).map (enlarge M e)),
    ← Functor.map_comp, ← Functor.map_comp, ← refineOpen_incl (M := M) e (le_refl p.dom),
    Functor.map_comp _ (refineOpen M e (le_refl p.dom)), Category.assoc, incl_germ,
    ← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  change p.app ≫ 𝟙 _ = withinOpen M (le_refl p.dom) ≫ p.app
  simp

@[reassoc] theorem imageIso_germ (hi : Function.Injective p.app.base.toFun) :
    (p.imageIso hi p.covers).hom ≫ sub X.ambient p.imageSet_subset = p.germ := by
  let _ := shrink_iso _ ((onSet M K).incl_shrink p.dom p.covers)
  apply (cancel_epi ((germFunctor).map ((onSet M K).incl p.dom))).mp
  erw [imageIso_hom, ← Category.assoc, incl_germ, incl_germ, sub, ← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (Category.comp_id p.app))

theorem spatialImage_germ : spatialImage p.germ = p.imageSet K := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let z : p.dom := ⟨x.val,p.covers x.property⟩
    refine ⟨z,x.property,?_⟩
    exact congrArg Subtype.val (point_of_rep p.germ _ _ p.incl_germ ⟨z,x.property⟩).symm
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,hz⟩,congrArg Subtype.val (point_of_rep p.germ _ _ p.incl_germ ⟨z,hz⟩)⟩

end Wormholes.Source.SmoothStack.GermRep.Chart
