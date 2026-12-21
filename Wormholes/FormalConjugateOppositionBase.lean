module

public import Wormholes.BoundaryConjugationLaws

/-!
# Conjugation of unitary isomorphisms between formal boundaries
-/

public section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

private theorem compare_ident {A C : Obj} (u : boundaryOps.Iso A C) :
    boundaryOps.comp u (boundaryOps.comp (boundaryOps.ident A) (boundaryGeometry.action.inv u)) =
      boundaryOps.ident C := by
  rw [boundaryGeometry.carrier.ident_comp, boundaryGeometry.action.comp_inv]

private theorem compare_comp {A A' C C' D D' : Obj}
    (a : boundaryOps.Iso A A') (b : boundaryOps.Iso C C') (c : boundaryOps.Iso D D')
    (v : boundaryOps.Iso C D) (u : boundaryOps.Iso A C) :
    boundaryOps.comp c (boundaryOps.comp (boundaryOps.comp v u) (boundaryGeometry.action.inv a)) =
      boundaryOps.comp (boundaryOps.comp c (boundaryOps.comp v (boundaryGeometry.action.inv b)))
        (boundaryOps.comp b (boundaryOps.comp u (boundaryGeometry.action.inv a))) := by
  apply boundaryGeometry.carrier.ext
  intro x
  simp only [boundaryGeometry.carrier.comp, carrier_inv_apply]

/-- Conjugation preserves identity isomorphisms. -/
theorem conjugateIso_ident (conjugation₂ : ConjugationConvention boundaryGeometry)
    (h : ConjugationConvention.BoundaryConjugationLaws conjugation₂) (X : FormalBoundary Obj) :
    conjugateIso conjugation₂ ((ops conjugation₂).ident X) = (ops conjugation₂).ident X.bar := by
  change boundaryOps.comp (compare boundaryGeometry X)
    (boundaryOps.comp (conjugation₂.ketLaws.iso (boundaryOps.ident (underlying bordisms X)))
      (boundaryGeometry.action.inv (compare boundaryGeometry X))) =
      boundaryOps.ident (underlying bordisms X.bar)
  erw [h.ident]
  exact compare_ident (compare boundaryGeometry X)

/-- Conjugation preserves composition of unitary isomorphisms. -/
theorem conjugateIso_comp (conjugation₂ : ConjugationConvention boundaryGeometry)
    (h : ConjugationConvention.BoundaryConjugationLaws conjugation₂)
    {X Y Z : FormalBoundary Obj} (v : (ops conjugation₂).Iso Y Z) (u : (ops conjugation₂).Iso X Y) :
    conjugateIso conjugation₂ ((ops conjugation₂).comp v u) =
      (ops conjugation₂).comp (conjugateIso conjugation₂ v) (conjugateIso conjugation₂ u) := by
  change boundaryOps.comp (compare boundaryGeometry Z)
    (boundaryOps.comp (conjugation₂.ketLaws.iso (boundaryOps.comp v u)) (boundaryGeometry.action.inv
      (compare boundaryGeometry X))) =
      boundaryOps.comp
        (boundaryOps.comp (compare boundaryGeometry Z) (boundaryOps.comp (conjugation₂.ketLaws.iso v)
          (boundaryGeometry.action.inv (compare boundaryGeometry Y))))
        (boundaryOps.comp (compare boundaryGeometry Y) (boundaryOps.comp (conjugation₂.ketLaws.iso u)
          (boundaryGeometry.action.inv (compare boundaryGeometry X))))
  erw [h.comp]
  exact compare_comp (compare boundaryGeometry X) (compare boundaryGeometry Y) (compare boundaryGeometry Z)
    (conjugation₂.ketLaws.iso v) (conjugation₂.ketLaws.iso u)

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
