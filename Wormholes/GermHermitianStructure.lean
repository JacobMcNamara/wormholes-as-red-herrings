module

public import Wormholes.FormalConjugateProjectionSquare
public import Wormholes.GermTimeReflection

/-!
# Hermitian structures on cooriented germs of spacetime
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

/-- On the underlying germs of spacetime, duality reverses the
arrow of time and ρ projects to the given pointwise reflection.
The equations specify this compatibility after applying π. -/
structure GermHermitianStructure (D : Over h π) where
  dualIso : ∀ A : Boundary boundaryGeometry,
    π.obj (conjugation₂.hermitianStructure.dual A) ≅ (CoorientedSlice.dual smoothModel).obj (π.obj A)
  natural : ∀ {A C : Boundary boundaryGeometry} (u : A ⟶ C),
    π.map (show inside boundaryGeometry (conjugation₂.hermitianStructure.dual A) ⟶ inside boundaryGeometry
      (conjugation₂.hermitianStructure.dual C) from
      conjugation₂.hermitianStructure.inverseDualIso u) ≫ (dualIso C).hom =
      (dualIso A).hom ≫ (CoorientedSlice.dual smoothModel).map (π.map u)
  reflection : ∀ A : Boundary boundaryGeometry, TimeReflection (π.obj A)
  rho : ∀ A : Boundary boundaryGeometry,
    π.map (show A ⟶ inside boundaryGeometry (conjugation₂.hermitianStructure.dual (bordisms.bar
      A)) from conjugation₂.hermitianStructure.rho A) ≫
      (dualIso (h.conjugationFunctor.obj A)).hom ≫ (CoorientedSlice.dual smoothModel).map (D.base.hom.app A) =
      (reflection A).change

/-- Represent X^∨ by the object given directly by duality. -/
def dualObject (conjugation₂ : ConjugationConvention boundaryGeometry) (X : FormalBoundary Obj) :
    Boundary (geometry conjugation₂) :=
  direct (conjugation₂.hermitianStructure.dual (underlying bordisms X))

/-- Use the identification with the formal conjugate to express ρ_X
as a morphism from X to X̄^∨. -/
def hermitian (conjugation₂ : ConjugationConvention boundaryGeometry) (X : FormalBoundary Obj) :
    inside (geometry conjugation₂) X ⟶ dualObject conjugation₂ X.bar :=
  boundaryOps.comp (conjugation₂.hermitianStructure.inverseDualIso (compare boundaryGeometry X))
    (conjugation₂.hermitianStructure.rho (underlying bordisms X))

def underlyingDualIso (M : GermHermitianStructure D) (X : FormalBoundary Obj) :
    D.project.obj (dualObject conjugation₂ X) ≅ (CoorientedSlice.dual smoothModel).obj (D.project.obj X) :=
  M.dualIso (underlying bordisms X) ≪≫ (CoorientedSlice.dual smoothModel).mapIso (D.coordinate X)

theorem project_hermitian (X : FormalBoundary Obj) :
    D.project.map (hermitian conjugation₂ X) =
      (D.coordinate X).inv ≫
      π.map (show inside boundaryGeometry (underlying bordisms X) ⟶ inside boundaryGeometry
        (conjugation₂.hermitianStructure.dual (bordisms.bar (underlying bordisms X))) from
        conjugation₂.hermitianStructure.rho (underlying bordisms X)) ≫
      π.map (show inside boundaryGeometry (conjugation₂.hermitianStructure.dual (bordisms.bar
        (underlying bordisms X))) ⟶
        inside boundaryGeometry (conjugation₂.hermitianStructure.dual (underlying bordisms
          X.bar)) from conjugation₂.hermitianStructure.inverseDualIso (compare boundaryGeometry X)) := by
  erw [← π.map_comp, ← Category.comp_id (π.map _)]
  rfl

end ConjugationConvention.Over

end Wormholes.Bordisms
