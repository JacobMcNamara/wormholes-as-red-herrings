module

public import Wormholes.SourceGermRep
public import Wormholes.SourceConjugation

/-!
# Conjugation on representatives of germs of spacetime

The equality over the base transports the specified subset along the
underlying manifold equality. This retains the full conjugated source
map and preserves the maps used for shrinking neighborhoods.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

namespace GermRep

theorem ext_ambient {X Y : sources.GermRep} (e : X.ambient = Y.ambient)
    (h : X.carrier = (eqToHom (congrArg (fun M : sources.XManifold => M.base) e)).toFun ⁻¹' Y.carrier) :
    X = Y := by
  cases X
  cases Y
  cases e
  exact congrArg (GermRep.mk _) h

theorem eqToHom_arrow {X Y : sources.GermRep} (e : X = Y) :
    (eqToHom e).arrow = eqToHom (congrArg GermRep.ambient e) := by
  subst e
  rfl

end GermRep

namespace Conjugation

variable (conjugation : sources.Conjugation) {X Y : sources.GermRep}

def onGermRep (X : sources.GermRep) : sources.GermRep where
  ambient := conjugation.bar.obj X.ambient
  carrier := (eqToHom (conjugation.base X.ambient)).toFun ⁻¹' X.carrier

theorem transport_subset_map {L L' R R' : Spacetime.{u} smoothModel} (e : L' = L) (e' : R' = R)
    (f : L ⟶ R) (g : L' ⟶ R') (S : Set L.space) (T : Set R.space)
    (h : g = eqToHom e ≫ f ≫ eqToHom e'.symm) (hf : Set.MapsTo f.toFun S T) :
    Set.MapsTo g.toFun ((eqToHom e).toFun ⁻¹' S) ((eqToHom e').toFun ⁻¹' T) ∧
      ((Function.Injective g.toFun ∧
        Set.SurjOn g.toFun ((eqToHom e).toFun ⁻¹' S) ((eqToHom e').toFun ⁻¹' T)) ↔
        (Function.Injective f.toFun ∧ Set.SurjOn f.toFun S T)) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst g
  exact ⟨hf,Iff.rfl⟩

def barGermRep : sources.GermRep ⥤ sources.GermRep where
  obj := conjugation.onGermRep
  map {X Y} f := ⟨conjugation.bar.map f.arrow, (transport_subset_map (conjugation.base X.ambient)
    (conjugation.base Y.ambient)
    f.arrow.base (conjugation.bar.map f.arrow).base X.carrier Y.carrier
    (Functor.congr_hom conjugation.overBase f.arrow) f.valid).1⟩
  map_id X := GermRep.hom_ext (conjugation.bar.map_id X.ambient)
  map_comp f g := GermRep.hom_ext (conjugation.bar.map_comp f.arrow g.arrow)

@[simp] theorem barGermRep_ambient (X : sources.GermRep) :
    (conjugation.barGermRep.obj X).ambient = conjugation.bar.obj X.ambient := rfl

@[simp] theorem barGermRep_arrow (f : X ⟶ Y) :
    (conjugation.barGermRep.map f).arrow = conjugation.bar.map f.arrow := rfl

@[simp] theorem barGermRep_shrink (f : X ⟶ Y) :
    GermRep.shrink sources (conjugation.barGermRep.map f) ↔ GermRep.shrink sources f :=
  (transport_subset_map (conjugation.base X.ambient) (conjugation.base Y.ambient)
    f.arrow.base (conjugation.bar.map f.arrow).base X.carrier Y.carrier
    (Functor.congr_hom conjugation.overBase f.arrow) f.valid).2

theorem barGermRep_obj_square (X : sources.GermRep) :
    conjugation.barGermRep.obj (conjugation.barGermRep.obj X) = X := by
  refine GermRep.ext_ambient (Functor.congr_obj conjugation.square X.ambient) ?_
  change (eqToHom (conjugation.base (conjugation.bar.obj X.ambient)) ≫
    eqToHom (conjugation.base X.ambient)).toFun ⁻¹'
    X.carrier = _
  rw [eqToHom_trans]
  rfl

theorem barGermRep_square : conjugation.barGermRep ⋙ conjugation.barGermRep = 𝟭 sources.GermRep := by
  refine CategoryTheory.Functor.ext conjugation.barGermRep_obj_square ?_
  intro X Y f
  apply GermRep.hom_ext
  simp only [GermRep.comp_arrow, GermRep.eqToHom_arrow]
  exact Functor.congr_hom conjugation.square f.arrow

def germRepEquivalence : sources.GermRep ≌ sources.GermRep :=
  CategoryTheory.Equivalence.mk conjugation.barGermRep conjugation.barGermRep
    (eqToIso conjugation.barGermRep_square.symm) (eqToIso conjugation.barGermRep_square)

end Conjugation

end Wormholes.Source.SmoothStack
