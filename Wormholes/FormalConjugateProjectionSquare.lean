module

public import Wormholes.FormalConjugateProjectionNatural
public import Wormholes.FormalConjugateOpposition
public import Wormholes.FormalConjugatePostcomposition

/-!
# On the strict presentation the ambient germ is unchanged on every arrow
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

/-- Regard an object as a member of its specified boundary groupoid. -/
def inside (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (A : Obj) : Boundary boundaryGeometry := A

/-- Conjugation on the groupoid of formal boundary objects. -/
def conjugationFunctor (h : BoundaryConjugationLaws conjugation₂) : Boundary (geometry conjugation₂) ⥤ Boundary
    (geometry conjugation₂) where
  obj X := FormalBoundary.bar X
  map := conjugateIso conjugation₂
  map_id := conjugateIso_ident conjugation₂ h
  map_comp f g := conjugateIso_comp conjugation₂ h g f

def doubleConjugation (h : BoundaryConjugationLaws conjugation₂) :
    𝟭 (Boundary (geometry conjugation₂)) ≅ conjugationFunctor h ⋙ conjugationFunctor h :=
  NatIso.ofComponents (fun X => {
    hom := (ops conjugation₂).double X
    inv := (geometry conjugation₂).action.inv ((ops conjugation₂).double X)
    hom_inv_id := (geometry conjugation₂).action.inv_comp _
    inv_hom_id := (geometry conjugation₂).action.comp_inv _ }) (fun {_ _} f =>
      (conjugateIso_twice conjugation₂ h f).symm)

/-- The component at A is induced by A = Ā̄. -/
theorem doubleConjugation_eq (h : BoundaryConjugationLaws conjugation₂) (X : FormalBoundary Obj) :
    (doubleConjugation h).hom.app X = eqToHom
      (show (inside (geometry conjugation₂) X) = FormalBoundary.bar X.bar from (bar_sq X).symm) := by
  cases X <;> rfl

theorem conjugationFunctor_doubleConjugation (h : BoundaryConjugationLaws conjugation₂) (X : FormalBoundary Obj) :
    (conjugationFunctor h).map ((doubleConjugation h).hom.app X) = (doubleConjugation h).hom.app X.bar :=
      conjugateIso_double conjugation₂ h X

def baseIso : conjugationFunctor h ⋙ D.project ≅ D.project :=
  NatIso.ofComponents (fun X => eqToIso (D.project_bar X)) (fun {_ _} f => D.project_conjugateIso f)

theorem base_twice (X : FormalBoundary Obj) :
    D.project.map ((doubleConjugation h).hom.app X) ≫ D.baseIso.hom.app X.bar ≫ D.baseIso.hom.app X =
      𝟙 (D.project.obj X) := by
  cases X with
  | direct A =>
    change D.project.map (𝟙 (inside (geometry conjugation₂) (direct A))) ≫ 𝟙 _ ≫ 𝟙 _ = _
    erw [D.project.map_id,Category.id_comp,Category.id_comp]
    rfl
  | formalConjugate A =>
    change D.project.map (𝟙 (inside (geometry conjugation₂) (formalConjugate A))) ≫ 𝟙 _ ≫ 𝟙 _ = _
    erw [D.project.map_id,Category.id_comp,Category.id_comp]
    rfl

/-- If a geometric spin lift covers the identity, so does the very
same lift in either presentation of a boundary. -/
theorem project_twist
    (spin : ∀ A : Boundary boundaryGeometry, π.map (show A ⟶ A from boundaryOps.twist A) = 𝟙 (π.obj A))
    (X : FormalBoundary Obj) :
    D.project.map (show (inside (geometry conjugation₂) X) ⟶ X from (ops conjugation₂).twist X) =
      𝟙 (D.project.obj X) := by
  change (D.coordinate X).inv ≫ π.map (show (inside boundaryGeometry (underlying bordisms X)) ⟶
    underlying bordisms X from
    boundaryOps.twist (underlying bordisms X)) ≫ (D.coordinate X).hom = _
  erw [spin (underlying bordisms X),Category.id_comp,Iso.inv_hom_id]
  rfl

end Over
end ConjugationConvention

end Wormholes.Bordisms
