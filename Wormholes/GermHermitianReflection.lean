module

public import Wormholes.GermHermitianStructure
public import Wormholes.GermTimeReflectionTransport

/-!
# The transformed Hermitian structure covers the same pointwise reflection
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

open CategoryTheory Spatial.Germ
namespace ConjugationConvention.Over
open FormalBoundary

universe w
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {smoothModel : ModelWithCorners ℝ F H} {conjugation₂ : ConjugationConvention boundaryGeometry}
    {h : BoundaryConjugationLaws conjugation₂} {π : Boundary boundaryGeometry ⥤ CoorientedSlice.{w} smoothModel}
      (D : Over h π)

variable (M : GermHermitianStructure D)

/-- On the underlying germ of spacetime, ρ_X acts by reflection
after the identification of the dual with reversal of the arrow of time. -/
theorem hermitian_projection (X : FormalBoundary Obj) :
    D.project.map (hermitian conjugation₂ X) ≫ (underlyingDualIso D M X.bar).hom ≫
        (CoorientedSlice.dual smoothModel).map (eqToHom (D.project_bar X)) =
      ((M.reflection (underlying bordisms X)).transport (D.coordinate X)).change := by
  let d := CoorientedSlice.dual smoothModel
  have hn := M.natural (change h X).hom
  have hx : π.map (change h X).hom ≫ (D.coordinate X.bar).hom ≫ eqToHom (D.project_bar X) =
      D.base.hom.app (underlying bordisms X) ≫ (D.coordinate X).hom := D.coordinate_bar X
  have he : (underlyingDualIso D M X.bar).hom =
      (M.dualIso (underlying bordisms X.bar)).hom ≫ d.map (D.coordinate X.bar).hom := rfl
  erw [D.project_hermitian, he, TimeReflection.transport_change, ← M.rho (underlying bordisms X)]
  erw [Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc _ (M.dualIso (underlying bordisms X.bar)).hom, hn]
  erw [Category.assoc, ← d.map_comp, ← d.map_comp, hx, d.map_comp,
    Category.assoc, Category.assoc]
  rfl

def reflectedGerm (X : FormalBoundary Obj) : TimeReflection (D.project.obj X) where
  change := D.project.map (hermitian conjugation₂ X) ≫ (underlyingDualIso D M X.bar).hom ≫
    (CoorientedSlice.dual smoothModel).map (eqToHom (D.project_bar X))
  fixed := by
    erw [hermitian_projection]
    exact TimeReflection.fixed _
  twice := by
    erw [hermitian_projection]
    exact TimeReflection.twice _

theorem reflectedGerm_eq (X : FormalBoundary Obj) :
    reflectedGerm D M X = (M.reflection (underlying bordisms X)).transport (D.coordinate X) :=
  TimeReflection.ext (hermitian_projection D M X)

end ConjugationConvention.Over

end Wormholes.Bordisms
