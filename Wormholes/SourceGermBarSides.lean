module

public import Wormholes.SourceGermBar
public import Wormholes.SourceGermCarries

/-!
# Conjugation of a cooriented germ

Conjugating the ambient 𝓧-manifold transports subsets by the underlying
base equality. Naturality of this equality transports the side condition
on a representative and therefore on the germ.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.Conjugation

open CategoryTheory GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} (conjugation : sources.Conjugation)
  {S X : sources.GermRep}

/-- The same subset on the manifold underlying the conjugate 𝓧-manifold. -/
def barSet (X : sources.GermRep) (s : Set X.ambient.base.space) :
    Set (conjugation.barGermRep.obj X).ambient.base.space :=
  (eqToHom (conjugation.base X.ambient)).toFun ⁻¹' s

theorem barSet_carrier (X : sources.GermRep) :
    conjugation.barSet X X.carrier = (conjugation.barGermRep.obj X).carrier := rfl

theorem barSet_compl (X : sources.GermRep) (s : Set X.ambient.base.space) :
    conjugation.barSet X sᶜ = (conjugation.barSet X s)ᶜ := rfl

theorem barSet_twice (X : sources.GermRep) (s : Set X.ambient.base.space) :
    conjugation.barSet (conjugation.barGermRep.obj X) (conjugation.barSet X s) =
      (eqToHom (congrArg (fun Y : sources.GermRep => Y.ambient.base)
        (conjugation.barGermRep_obj_square X))).toFun ⁻¹' s := by
  change (eqToHom (conjugation.base (conjugation.bar.obj X.ambient)) ≫
    eqToHom (conjugation.base X.ambient)).toFun ⁻¹' s = _
  rw [eqToHom_trans]
  rfl

theorem barSet_preimage (f : S ⟶ X) (t : Set X.ambient.base.space) :
    (conjugation.barGermRep.map f).arrow.base.toFun ⁻¹' conjugation.barSet X t =
      conjugation.barSet S (f.arrow.base.toFun ⁻¹' t) := by
  have e : (conjugation.bar.map f.arrow).base =
      eqToHom (conjugation.base S.ambient) ≫ f.arrow.base ≫ eqToHom (conjugation.base X.ambient).symm :=
    Functor.congr_hom conjugation.overBase f.arrow
  change ((conjugation.bar.map f.arrow).base ≫ eqToHom (conjugation.base X.ambient)).toFun ⁻¹' t =
    (eqToHom (conjugation.base S.ambient) ≫ f.arrow.base).toFun ⁻¹' t
  rw [e, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem mem_barSet_map (f : S ⟶ X) (t : Set X.ambient.base.space)
    (z : (conjugation.barGermRep.obj S).ambient.base.space) :
    (conjugation.barGermRep.map f).arrow.base z ∈ conjugation.barSet X t ↔
      f.arrow.base ((eqToHom (conjugation.base S.ambient)) z) ∈ t :=
  Set.ext_iff.mp (conjugation.barSet_preimage f t) z

variable {s : Set S.ambient.base.space} {t : Set X.ambient.base.space}
  {f : (germs sources).obj S ⟶ (germs sources).obj X}

theorem carriesSide (h : CarriesSide f s t) :
    CarriesSide (S := conjugation.barGermRep.obj S) (X := conjugation.barGermRep.obj X)
      (conjugation.germBar.map f) (conjugation.barSet S s) (conjugation.barSet X t) := by
  obtain ⟨D,r,hr,p,e,hp⟩ := h
  refine ⟨conjugation.barGermRep.obj D,conjugation.barGermRep.map r,(conjugation.barGermRep_shrink r).mpr hr,
    conjugation.barGermRep.map p,?_,?_⟩
  · have he := conjugation.germBar.congr_map e
    rw [conjugation.germBar.map_comp,conjugation.germBar_map,conjugation.germBar_map] at he
    exact he
  · intro z
    rw [conjugation.mem_barSet_map,conjugation.mem_barSet_map]
    exact hp _

theorem omitsSide (h : OmitsSide f s) :
    OmitsSide (S := conjugation.barGermRep.obj S) (X := conjugation.barGermRep.obj X)
      (conjugation.germBar.map f) (conjugation.barSet S s) :=
  conjugation.carriesSide (f := f) (s := sᶜ) (t := X.carrier) h

end Wormholes.Source.SmoothStack.Conjugation
