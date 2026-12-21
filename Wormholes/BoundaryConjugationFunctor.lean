module

public import Wormholes.BoundaryConjugationLaws
public import Wormholes.FormalConjugateGroupoid

/-!
# Conjugation on the groupoid of boundaries (3.14)

The functor sends A to Ā and a unitary isomorphism f to f̄.
The identifications A ≅ Ā̄ give a natural isomorphism from the identity
functor to the square of conjugation.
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
variable {conjugation₂ : ConjugationConvention boundaryGeometry}
namespace BoundaryConjugationLaws

def conjugationFunctor (h : BoundaryConjugationLaws conjugation₂) : Boundary boundaryGeometry ⥤ Boundary
    boundaryGeometry where
  obj A := bordisms.bar A
  map f := conjugation₂.ketLaws.iso f
  map_id := h.ident
  map_comp f g := h.comp g f

def doubleConjugation (h : BoundaryConjugationLaws conjugation₂) : 𝟭 (Boundary boundaryGeometry) ≅ h.conjugationFunctor
    ⋙ h.conjugationFunctor :=
  NatIso.ofComponents (fun A => {
    hom := boundaryOps.double A
    inv := boundaryGeometry.action.inv (boundaryOps.double A)
    hom_inv_id := boundaryGeometry.action.inv_comp _
    inv_hom_id := boundaryGeometry.action.comp_inv _ }) (fun {_ _} f => (h.natural f).symm)

theorem conjugationFunctor_doubleConjugation (h : BoundaryConjugationLaws conjugation₂) (A : Boundary boundaryGeometry) :
    h.conjugationFunctor.map (h.doubleConjugation.hom.app A) = h.doubleConjugation.hom.app
      (h.conjugationFunctor.obj A) := h.coherent A

end BoundaryConjugationLaws

/-- For a functor π, identify π(Ā) with π(A) naturally in A.
Applying the identification twice gives the inverse of the image
of A ≅ Ā̄. For example, conjugation preserves the underlying germ
of spacetime with its arrow of time. -/
structure Over {C : Type*} [Category C] (h : BoundaryConjugationLaws conjugation₂) (π : Boundary boundaryGeometry ⥤ C) where
  base : h.conjugationFunctor ⋙ π ≅ π
  twice : ∀ A, π.map (h.doubleConjugation.hom.app A) ≫ base.hom.app (h.conjugationFunctor.obj A) ≫
    base.hom.app A =
    𝟙 (π.obj A)

end ConjugationConvention

end Wormholes.Bordisms
