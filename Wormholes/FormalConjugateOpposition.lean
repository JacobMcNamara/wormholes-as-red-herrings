module

public import Wormholes.FormalConjugateOppositionBase

/-!
# Double conjugation of unitary isomorphisms between formal boundaries
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

private theorem transport_square {A C A₂ C₂ U V X Y : Obj}
    (u : boundaryOps.Iso A C) (v : boundaryOps.Iso A₂ C₂) (dA : boundaryOps.Iso A A₂) (dC : boundaryOps.Iso C C₂)
    (fA : boundaryOps.Iso A₂ U) (fC : boundaryOps.Iso C₂ V) (gA : boundaryOps.Iso U X) (gC : boundaryOps.Iso V Y)
    (hv : boundaryOps.comp v dA = boundaryOps.comp dC u) :
    boundaryOps.comp (boundaryOps.comp gC (boundaryOps.comp (boundaryOps.comp fC (boundaryOps.comp v
      (boundaryGeometry.action.inv fA)))
      (boundaryGeometry.action.inv gA))) (boundaryOps.comp gA (boundaryOps.comp fA dA)) =
      boundaryOps.comp (boundaryOps.comp gC (boundaryOps.comp fC dC)) u := by
  apply boundaryGeometry.carrier.ext
  intro x
  have he := congrArg (fun w => boundaryGeometry.carrier.map gC (boundaryGeometry.carrier.map fC
    (boundaryGeometry.carrier.map w x))) hv
  simpa only [boundaryGeometry.carrier.comp, carrier_inv_apply] using he

/-- The identification of each formal boundary with its double
conjugate is natural in unitary isomorphisms. -/
theorem conjugateIso_twice (conjugation₂ : ConjugationConvention boundaryGeometry)
    (h : ConjugationConvention.BoundaryConjugationLaws conjugation₂)
    {X Y : FormalBoundary Obj} (u : (ops conjugation₂).Iso X Y) :
    (ops conjugation₂).comp (conjugateIso conjugation₂ (conjugateIso conjugation₂ u))
      ((ops conjugation₂).double X) =
      (ops conjugation₂).comp ((ops conjugation₂).double Y) u := by
  change boundaryOps.Iso (underlying bordisms X) (underlying bordisms Y) at u
  change boundaryOps.comp (conjugateIso conjugation₂ (X := X.bar) (Y := Y.bar) (conjugateIso conjugation₂ (X :=
    X) (Y := Y) u))
      (equalityIso (boundaryOps := boundaryOps) (congrArg (underlying bordisms) (bar_sq X).symm)) =
    boundaryOps.comp (equalityIso (boundaryOps := boundaryOps) (congrArg (underlying bordisms)
      (bar_sq Y).symm)) u
  rw [← cancel (boundaryGeometry := boundaryGeometry) X, ← cancel (boundaryGeometry := boundaryGeometry) Y]
  unfold conjugateIso
  erw [h.comp, h.comp, h.inverse, h.compare, h.compare]
  exact transport_square u (conjugation₂.ketLaws.iso (conjugation₂.ketLaws.iso u))
    (boundaryOps.double (underlying bordisms X)) (boundaryOps.double (underlying bordisms Y))
    (barCompare boundaryGeometry X) (barCompare boundaryGeometry Y) (compare boundaryGeometry X.bar)
      (compare boundaryGeometry Y.bar) (h.natural u)

/-- Conjugation preserves the identification with the double conjugate. -/
theorem conjugateIso_double (conjugation₂ : ConjugationConvention boundaryGeometry)
    (h : ConjugationConvention.BoundaryConjugationLaws conjugation₂) (X : FormalBoundary Obj) :
    conjugateIso conjugation₂ ((ops conjugation₂).double X) = (ops conjugation₂).double X.bar := by
  cases X with
  | direct A => exact conjugateIso_ident conjugation₂ h (direct A)
  | formalConjugate A => exact conjugateIso_ident conjugation₂ h (formalConjugate A)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
