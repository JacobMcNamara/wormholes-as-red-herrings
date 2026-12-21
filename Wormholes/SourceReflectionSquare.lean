module

public import Wormholes.SourceSliceDescent
public import Wormholes.SourceLocalRestriction
public import Wormholes.SourceTimeTranslationsReflect

/-!
# Testing involutivity on a germ of spacetime

On a product with time translations ℝ × B the translates of any neighborhood
of {0} × B cover the product. Two 𝓧-preserving local diffeomorphisms
commuting with translations therefore agree if their germs along
{0} × B agree. We apply this to the square of a reflection followed
by conjugation. This argument uses a global product. Theorem 1.1
itself requires translations only near B.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  {translations : TimeTranslationsOnProduct sources SpatialFactor} {conjugation : sources.Conjugation}

/-- Equivariance propagates agreement on a neighborhood of time zero. -/
theorem ext_of_patch {U Y : sources.XManifold} (i : U ⟶ translations.ambient)
    (hi : translations.zeroSlice.carrier ⊆ Set.range i.base.toFun)
    {a b : translations.ambient ⟶ Y} (σ : ℝ → (Y ⟶ Y))
    (ha : ∀ t, translations.timeTranslation t ≫ a = a ≫ σ t) (hb : ∀ t, translations.timeTranslation t ≫ b =
      b ≫ σ t)
    (he : i ≫ a = i ≫ b) : a = b := by
  let p := fun t => i ≫ translations.timeTranslation t
  have k (t : ℝ) : p t ≫ a = p t ≫ b := by
    unfold p
    rw [Category.assoc, Category.assoc, ha, hb, ← Category.assoc, he, Category.assoc]
  refine hom_ext_of_cover (J := Spacetime.site smoothModel) (U := fun _ : ℝ => U) p
    (translations.timeChart.cover i.base hi) ?_ k
  apply Spacetime.hom_ext
  intro x
  let z := translations.coordinates.symm (0, (translations.coordinates x).2)
  have hz : translations.coordinates z = (0, (translations.coordinates x).2) :=
    translations.coordinates.apply_symm_apply _
  have hm : z ∈ translations.zeroSlice.carrier := congrArg Prod.fst hz
  obtain ⟨y,hy⟩ := hi hm
  have hx : (p (translations.coordinates x).1).base y = x := by
    apply translations.coordinates.injective
    change translations.coordinates ((translations.timeTranslation (translations.coordinates x).1).base
      (i.base y)) = translations.coordinates x
    rw [translations.coord, hy, hz, add_zero]
  exact (congrArg a.base.toFun hx.symm).trans
    ((congrArg (fun f : U ⟶ Y => f.base y) (k (translations.coordinates x).1)).trans (congrArg b.base.toFun hx))

/-- Agreement as germs along {0} × B includes the identification
of the 𝓧-structures, hence suffices to prove equality globally. -/
theorem ext_of_zeroSlice {S : sources.GermRep} {p q : translations.zeroSlice ⟶ S}
    (σ : ℝ → (S.ambient ⟶ S.ambient))
    (hp : ∀ t, translations.timeTranslation t ≫ p.arrow = p.arrow ≫ σ t)
    (hq : ∀ t, translations.timeTranslation t ≫ q.arrow = q.arrow ≫ σ t)
    (he : (germs sources).map p = (germs sources).map q) : p = q := by
  obtain ⟨T,s,hs,h⟩ := (map_eq_iff p q).mp he
  apply hom_ext
  refine ext_of_patch (translations := translations) s.arrow ?_ σ hp hq (congrArg Hom.arrow h)
  intro x hx
  obtain ⟨y,_,hy⟩ := hs.2 hx
  exact ⟨y,hy⟩

namespace Reflect
variable (j : translations.Reflect conjugation)

/-- The reflection followed by its conjugate gives the identity
on the 𝓧-manifold, including its 𝓧-structure. -/
def Involutive : Prop :=
  j.reflection.hom ≫ conjugation.bar.map j.reflection.hom = eqToHom (Functor.congr_obj conjugation.square
    translations.ambient).symm

theorem involutive_iff_zeroSlice :
    j.Involutive ↔ j.zeroSlice.hom ≫ conjugation.germBar.map j.zeroSlice.hom =
      eqToHom (Functor.congr_obj conjugation.germBar_square ((germs sources).obj
        translations.zeroSlice)).symm := by
  let S := conjugation.barGermRep.obj (conjugation.barGermRep.obj translations.zeroSlice)
  let p : translations.zeroSlice ⟶ S := j.zeroSliceIso.hom ≫ conjugation.barGermRep.map j.zeroSliceIso.hom
  let q : translations.zeroSlice ⟶ S := eqToHom (conjugation.barGermRep_obj_square translations.zeroSlice).symm
  have h : j.Involutive ↔ p = q := by
    rw [show p = q ↔ p.arrow = q.arrow from ⟨congrArg Hom.arrow, hom_ext⟩]
    unfold q
    rw [eqToHom_arrow]
    rfl
  rw [h]
  have he : (germs sources).map q =
      eqToHom (Functor.congr_obj conjugation.germBar_square ((germs sources).obj
        translations.zeroSlice)).symm := by
    unfold q
    rw [eqToHom_map]
    rfl
  have hp : (germs sources).map p = j.zeroSlice.hom ≫ conjugation.germBar.map j.zeroSlice.hom := by
    unfold p zeroSlice
    erw [Functor.map_comp, conjugation.germBar_map]
    rfl
  rw [← he, ← hp]
  refine ⟨congrArg (germs sources).map, ext_of_zeroSlice (translations := translations)
    (fun t => conjugation.bar.map (conjugation.bar.map (translations.timeTranslation t))) ?_ ?_⟩
  · intro t
    change translations.timeTranslation t ≫ j.reflection.hom ≫ conjugation.bar.map j.reflection.hom =
      (j.reflection.hom ≫ conjugation.bar.map j.reflection.hom) ≫ conjugation.bar.map (conjugation.bar.map
        (translations.timeTranslation t))
    rw [← Category.assoc, j.intertwine, Category.assoc, ← Functor.map_comp,
      j.intertwine, neg_neg, Functor.map_comp, Category.assoc]
  · intro t
    unfold q
    rw [eqToHom_arrow]
    change _ = _ ≫ (conjugation.bar ⋙ conjugation.bar).map (translations.timeTranslation t)
    rw [Functor.congr_hom conjugation.square]
    erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl

end Reflect
end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
