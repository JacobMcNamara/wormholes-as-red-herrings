module

public import Wormholes.BoundaryConjugationFunctor

/-!
# Transport the projection to ambient germs across formal conjugates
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

def root : FormalBoundary Obj → Obj
  | direct A => A
  | formalConjugate A => A

@[simp] theorem root_bar (X : FormalBoundary Obj) : root X.bar = root X := by cases X <;> rfl

def coordinate (D : Over h π) (X : FormalBoundary Obj) :
    π.obj (underlying bordisms X) ≅ π.obj (root X) :=
  match X with
  | direct A => Iso.refl (π.obj A)
  | formalConjugate A => D.base.app A

/-- Present both labels over the very same ambient object. -/
def project (D : Over h π) : Boundary (geometry conjugation₂) ⥤ C where
  obj X := π.obj (root X)
  map {X Y} f := (D.coordinate X).inv ≫ π.map ((forgetBoundary conjugation₂).map f) ≫ (D.coordinate Y).hom
  map_id X := by
    erw [(forgetBoundary conjugation₂).map_id, π.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {X Y V} f g := by
    erw [(forgetBoundary conjugation₂).map_comp, π.map_comp]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    rfl

def projectIso : forgetBoundary conjugation₂ ⋙ π ≅ D.project :=
  NatIso.ofComponents (fun X => D.coordinate X) (by
    intro X Y f
    change π.map ((forgetBoundary conjugation₂).map f) ≫ (D.coordinate Y).hom = (D.coordinate X).hom ≫
      (D.coordinate X).inv ≫ π.map ((forgetBoundary conjugation₂).map f) ≫ (D.coordinate Y).hom
    erw [Iso.hom_inv_id_assoc]
    rfl)

theorem project_bar (X : FormalBoundary Obj) : D.project.obj X.bar = D.project.obj X :=
  congrArg π.obj (root_bar X)

theorem project_direct (A : Boundary boundaryGeometry) : D.project.obj (direct A) = π.obj A := rfl

theorem project_direct_map {A A' : Boundary boundaryGeometry} (u : A ⟶ A') :
    D.project.map ((directBoundary conjugation₂).map u) = π.map u := by
  change 𝟙 _ ≫ π.map u ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The comparison after changing the label twice is exactly the inverse
double. Its two projections cancel by the specified coherence on germs. -/
theorem coordinate_bar (X : FormalBoundary Obj) :
    π.map (show h.conjugationFunctor.obj (underlying bordisms X) ⟶ (underlying bordisms X.bar :
      Boundary boundaryGeometry) from compare boundaryGeometry X) ≫
        (D.coordinate X.bar).hom ≫ eqToHom (D.project_bar X) =
      D.base.hom.app (underlying bordisms X) ≫ (D.coordinate X).hom := by
  cases X with
  | direct A =>
    change π.map (𝟙 (h.conjugationFunctor.obj A)) ≫ D.base.hom.app A ≫ 𝟙 _ = D.base.hom.app A ≫ 𝟙 _
    erw [π.map_id, Category.id_comp]
  | formalConjugate A =>
    change π.map (h.doubleConjugation.inv.app A) ≫ 𝟙 _ ≫ 𝟙 _ =
      D.base.hom.app (h.conjugationFunctor.obj A) ≫ D.base.hom.app A
    rw [Category.id_comp, Category.comp_id]
    apply (cancel_epi (π.map (h.doubleConjugation.hom.app A))).mp
    erw [D.twice A, ← π.map_comp, Iso.hom_inv_id_app,π.map_id]
    rfl

end Over
end ConjugationConvention

end Wormholes.Bordisms
