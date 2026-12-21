module

public import Wormholes.SourceTimeTranslations
public import Wormholes.SourceGermCarries

/-!
# The slice at time zero in a neighborhood with local time translations

An injective 𝓧-preserving local diffeomorphism whose image contains the entire slice identifies
the germ along its preimage with the original slice germ. Pulling back a
side by the specified base map gives the corresponding side on the patch.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Set

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (translations : TimeTranslationsOnProduct sources SpatialFactor) {N : sources.XManifold} (a : N ⟶
    translations.ambient)

local notation "germOf" => Functor.obj (germs sources)

section

variable (i : N.base ⟶ translations.ambient.base) (ha' : a.base = i)

def patchSliceMapOfBase : onSet N (i.toFun ⁻¹' translations.zeroSlice.carrier) ⟶ translations.zeroSlice :=
  ⟨a, fun x hx => (show a.base x ∈ translations.zeroSlice.carrier by rw [ha']; exact hx)⟩

variable (hi : Function.Injective i.toFun) (h0 : translations.zeroSlice.carrier ⊆ range i.toFun)

include hi h0 in
theorem patchSliceOfBase_shrink : shrink sources (translations.patchSliceMapOfBase a i ha') := by
  subst i
  refine ⟨hi,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := h0 hy
  exact ⟨x,hy,rfl⟩

def patchSliceOfBase :
    germOf (onSet N (i.toFun ⁻¹' translations.zeroSlice.carrier)) ≅ germOf translations.zeroSlice :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (translations.patchSliceOfBase_shrink a i ha' hi h0)

theorem patchSliceOfBase_hom :
    (translations.patchSliceOfBase a i ha' hi h0).hom = (germs sources).map (translations.patchSliceMapOfBase
      a i ha') := rfl

theorem patchSliceOfBase_carries (side : Set translations.ambient.base.space) :
    CarriesSide (translations.patchSliceOfBase a i ha' hi h0).hom (i.toFun ⁻¹' side) side := by
  subst i
  let S := onSet N (a.base.toFun ⁻¹' translations.zeroSlice.carrier)
  exact ⟨S,𝟙 S,(shrink sources).id_mem S,translations.patchSliceMapOfBase a a.base rfl,
    by rw [(germs sources).map_id, Category.id_comp]; rfl,fun _ => Iff.rfl⟩

theorem patchSliceOfBase_point (x : (onSet N (i.toFun ⁻¹' translations.zeroSlice.carrier)).carrier) :
    (point (translations.patchSliceOfBase a i ha' hi h0).hom x).val = i x.val := by
  subst i
  exact point_map_val (translations.patchSliceMapOfBase a a.base rfl) x

end

variable (ha : Function.Injective a.base.toFun) (h0 : translations.zeroSlice.carrier ⊆ range a.base.toFun)

def patchSlice : germOf (onSet N (a.base.toFun ⁻¹' translations.zeroSlice.carrier)) ≅ germOf
    translations.zeroSlice :=
  translations.patchSliceOfBase a a.base rfl ha h0

theorem patchSlice_hom :
    (translations.patchSlice a ha h0).hom = (germs sources).map (translations.patchSliceMapOfBase a a.base
      rfl) := rfl

theorem patchSlice_carries (side : Set translations.ambient.base.space) :
    CarriesSide (translations.patchSlice a ha h0).hom (a.base.toFun ⁻¹' side) side :=
  translations.patchSliceOfBase_carries a a.base rfl ha h0 side

theorem patchSlice_point (x : (onSet N (a.base.toFun ⁻¹' translations.zeroSlice.carrier)).carrier) :
    (point (translations.patchSlice a ha h0).hom x).val = a.base x.val :=
  translations.patchSliceOfBase_point a a.base rfl ha h0 x

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
