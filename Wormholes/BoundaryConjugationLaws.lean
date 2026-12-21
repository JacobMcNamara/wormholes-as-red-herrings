module

public import Wormholes.FormalConjugateKetAction
public import Wormholes.FormalConjugateCoherence

/-!
# Conjugation of unitary isomorphisms of spatial manifolds (3.14)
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

namespace ConjugationConvention

/-- Conjugation preserves identities and composition, is compatible
with A ≅ Ā̄, and sends f ∘ N to f̄ ∘ N̄. These equations compare formal
conjugates with conjugation on the given boundaries. -/
structure BoundaryConjugationLaws (conjugation₂ : ConjugationConvention boundaryGeometry) : Prop where
  ident : ∀ A, conjugation₂.ketLaws.iso (boundaryOps.ident A) = boundaryOps.ident (bordisms.bar A)
  comp : ∀ {A C D : Obj} (v : boundaryOps.Iso C D) (u : boundaryOps.Iso A C),
    conjugation₂.ketLaws.iso (boundaryOps.comp v u) = boundaryOps.comp (conjugation₂.ketLaws.iso v)
      (conjugation₂.ketLaws.iso u)
  natural : ∀ {A C : Obj} (u : boundaryOps.Iso A C),
    boundaryOps.comp (conjugation₂.ketLaws.iso (conjugation₂.ketLaws.iso u)) (boundaryOps.double A) =
      boundaryOps.comp (boundaryOps.double C) u
  coherent : ∀ A, conjugation₂.ketLaws.iso (boundaryOps.double A) = boundaryOps.double (bordisms.bar A)
  post : ∀ {A C D : Obj} (v : boundaryOps.Iso C D) (f : bordisms.Hom A C),
    conjugation₁.conj (boundaryOps.post v f) = boundaryOps.post (conjugation₂.ketLaws.iso v)
      (conjugation₁.conj f)

namespace BoundaryConjugationLaws
variable {conjugation₂ : ConjugationConvention boundaryGeometry} (h : BoundaryConjugationLaws conjugation₂)
include h

theorem formalBoundary_coherent : FormalBoundary.Coherent boundaryGeometry := by
  intro A C f
  erw [h.post,h.coherent]
  rfl

theorem inverse {A C : Obj} (u : boundaryOps.Iso A C) :
    conjugation₂.ketLaws.iso (boundaryGeometry.action.inv u) = boundaryGeometry.action.inv
      (conjugation₂.ketLaws.iso u) := by
  have e := h.comp (boundaryGeometry.action.inv u) u
  erw [boundaryGeometry.action.inv_comp, h.ident] at e
  erw [← boundaryGeometry.carrier.comp_ident (conjugation₂.ketLaws.iso (boundaryGeometry.action.inv u)),
    ← boundaryGeometry.action.comp_inv (conjugation₂.ketLaws.iso
      u), ← boundaryGeometry.carrier.comp_assoc, ← e, boundaryGeometry.carrier.ident_comp]

theorem compare (X : FormalBoundary Obj) :
    conjugation₂.ketLaws.iso (FormalBoundary.compare boundaryGeometry X) =
      FormalBoundary.barCompare boundaryGeometry X := by
  cases X with
  | direct A => exact h.ident _
  | formalConjugate A =>
    change conjugation₂.ketLaws.iso (boundaryGeometry.action.inv (boundaryOps.double A)) =
      boundaryGeometry.action.inv (boundaryOps.double (bordisms.bar A))
    erw [h.inverse,h.coherent]
    rfl

end BoundaryConjugationLaws
end ConjugationConvention

end Wormholes.Bordisms
