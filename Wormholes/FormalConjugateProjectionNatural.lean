module

public import Wormholes.FormalConjugateProjection

/-!
# Conjugation is the identity on every projected neighborhood map
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

open CategoryTheory
namespace ConjugationConvention
open FormalBoundary
namespace Over

variable {C : Type*} [Category C] {conjugation₂ : ConjugationConvention boundaryGeometry}
    {h : BoundaryConjugationLaws conjugation₂} {π : Boundary boundaryGeometry ⥤ C} (D : Over h π)

def change (h : BoundaryConjugationLaws conjugation₂) (X : FormalBoundary Obj) :
    h.conjugationFunctor.obj (underlying bordisms X) ≅ (underlying bordisms X.bar :
      Boundary boundaryGeometry) where
  hom := compare boundaryGeometry X
  inv := boundaryGeometry.action.inv (compare boundaryGeometry X)
  hom_inv_id := boundaryGeometry.action.inv_comp _
  inv_hom_id := boundaryGeometry.action.comp_inv _

theorem change_natural {X Y : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y) :
    (change h X).hom ≫ (forgetBoundary conjugation₂).map (conjugateIso conjugation₂ u) =
      h.conjugationFunctor.map ((forgetBoundary conjugation₂).map u) ≫ (change h Y).hom := by
  change boundaryOps.comp (boundaryOps.comp (compare boundaryGeometry Y)
    (boundaryOps.comp (conjugation₂.ketLaws.iso u)
    (boundaryGeometry.action.inv (compare boundaryGeometry X)))) (compare boundaryGeometry X) =
      boundaryOps.comp (compare boundaryGeometry Y) (conjugation₂.ketLaws.iso u)
  erw [boundaryGeometry.carrier.comp_assoc, boundaryGeometry.carrier.comp_assoc,
    boundaryGeometry.action.inv_comp, boundaryGeometry.carrier.comp_ident]
  rfl

theorem coordinate_natural {X Y : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y) :
    (D.coordinate X).hom ≫ D.project.map u =
      π.map ((forgetBoundary conjugation₂).map u) ≫ (D.coordinate Y).hom :=
  (D.projectIso.hom.naturality u).symm

/-- After displaying the two source structures over the same ambient
object, their conjugation acts as the identity on the projected arrow.
All possible action on the internal lift is retained. -/
theorem project_conjugateIso {X Y : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y) :
    D.project.map (conjugateIso conjugation₂ u) ≫ eqToHom (D.project_bar Y) =
      eqToHom (D.project_bar X) ≫ D.project.map u := by
  apply (cancel_epi (D.coordinate X.bar).hom).mp
  apply (cancel_epi (π.map (change h X).hom)).mp
  have hb := D.base.hom.naturality ((forgetBoundary conjugation₂).map u)
  change π.map (h.conjugationFunctor.map ((forgetBoundary conjugation₂).map u)) ≫ D.base.hom.app
    (underlying bordisms Y) =
    D.base.hom.app (underlying bordisms X) ≫ π.map ((forgetBoundary conjugation₂).map u) at hb
  have hx : π.map (change h X).hom ≫ (D.coordinate X.bar).hom ≫ eqToHom (D.project_bar X) =
      D.base.hom.app (underlying bordisms X) ≫ (D.coordinate X).hom := D.coordinate_bar X
  erw [← Category.assoc (D.coordinate X.bar).hom, D.coordinate_natural,
    Category.assoc, ← Category.assoc (π.map (change h X).hom), ← π.map_comp,
    change_natural, π.map_comp, Category.assoc, D.coordinate_bar,
    ← Category.assoc (D.coordinate X.bar).hom, ← Category.assoc (π.map (change h X).hom),
    hx]
  erw [← Category.assoc, hb, Category.assoc, Category.assoc, D.coordinate_natural]
  rfl

end Over
end ConjugationConvention

end Wormholes.Bordisms
