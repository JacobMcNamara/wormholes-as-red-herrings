module

public import Wormholes.FormalConjugate

/-!
# Conjugating twice on bordisms between formal boundaries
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

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

/-- Conjugating the identification A ≃ Ā̄ gives the identification for Ā.
Here the identity is tested by changing the outgoing boundary identification.
Input relabelings follow by the dagger law. -/
def Coherent (_E : boundaryOps.BoundaryGeometry.{a}) : Prop :=
  ∀ {A C} (f : bordisms.Hom A C), conjugation₁.conj (boundaryOps.post (boundaryOps.double C) f) =
    boundaryOps.post (boundaryOps.double (bordisms.bar C)) (conjugation₁.conj f)

/-- The isomorphism obtained by conjugating the formula for `compare boundaryGeometry X`.
The compatibility with postcomposition is proved below using `Coherent`. -/
def barCompare (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (X : FormalBoundary Obj) :
    boundaryOps.Iso (bordisms.bar (bordisms.bar (underlying bordisms X)))
      (bordisms.bar (underlying bordisms X.bar)) :=
  match X with
  | direct A => boundaryOps.ident (bordisms.bar (bordisms.bar A))
  | formalConjugate A => boundaryGeometry.action.inv (boundaryOps.double (bordisms.bar A))

theorem cancel (X : FormalBoundary Obj) :
    boundaryOps.comp (compare boundaryGeometry X.bar) (boundaryOps.comp (barCompare boundaryGeometry X)
      (boundaryOps.double (underlying bordisms X))) =
      equalityIso (boundaryOps := boundaryOps) (congrArg (underlying bordisms) (bar_sq X).symm) := by
  cases X with
  | direct A =>
    change boundaryOps.comp (boundaryGeometry.action.inv (boundaryOps.double A))
      (boundaryOps.comp (boundaryOps.ident _) (boundaryOps.double A)) = boundaryOps.ident A
    erw [boundaryGeometry.carrier.ident_comp,boundaryGeometry.action.inv_comp]
  | formalConjugate A =>
    change boundaryOps.comp (boundaryOps.ident _) (boundaryOps.comp (boundaryGeometry.action.inv
      (boundaryOps.double (bordisms.bar A)))
      (boundaryOps.double (bordisms.bar A))) = boundaryOps.ident (bordisms.bar A)
    erw [boundaryGeometry.carrier.ident_comp,boundaryGeometry.action.inv_comp]

variable (hc : Coherent boundaryGeometry)
include hc

theorem compare_post (X : FormalBoundary Obj) {A : Obj} (f : bordisms.Hom A (bordisms.bar (underlying bordisms
    X))) :
    conjugation₁.conj (boundaryOps.post (compare boundaryGeometry X) f) = boundaryOps.post
      (barCompare boundaryGeometry X) (conjugation₁.conj f) := by
  cases X with
  | direct C =>
    change conjugation₁.conj (boundaryOps.post (boundaryOps.ident _) f) = boundaryOps.post (boundaryOps.ident
      _) (conjugation₁.conj f)
    erw [boundaryGeometry.action.ident,boundaryGeometry.action.ident]
  | formalConjugate C =>
    apply (boundaryGeometry.action.post_equiv (boundaryOps.double (bordisms.bar C))).1
    change boundaryOps.post (boundaryOps.double (bordisms.bar C)) (conjugation₁.conj (boundaryOps.post
      (boundaryGeometry.action.inv (boundaryOps.double C)) f)) =
      boundaryOps.post (boundaryOps.double (bordisms.bar C)) (boundaryOps.post (boundaryGeometry.action.inv
        (boundaryOps.double (bordisms.bar C))) (conjugation₁.conj f))
    erw [← hc, boundaryGeometry.action.post_post_inv, boundaryGeometry.action.post_post_inv]
    rfl

include conjugation₂ in
theorem compare_pre (X : FormalBoundary Obj) {A : Obj} (f : bordisms.Hom (bordisms.bar (underlying bordisms
    X)) A) :
    conjugation₁.conj (boundaryOps.pre (compare boundaryGeometry X) f) = boundaryOps.pre
      (barCompare boundaryGeometry X) (conjugation₁.conj f) := by
  unfold BoundaryOps.pre
  erw [conjugation₂.conjugation.dagger, compare_post hc, conjugation₂.conjugation.dagger]
  rfl

include conjugation₂ in
theorem barHom_twice (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y)) :
    barHom boundaryGeometry (X := X.bar) (Y := Y.bar) (barHom boundaryGeometry (X := X) (Y := Y) f) =
      cast (congrArg₂ (fun U V => bordisms.Hom (underlying bordisms U) (underlying bordisms V))
        (bar_sq X).symm (bar_sq Y).symm) f := by
  unfold barHom
  erw [compare_post hc, compare_pre conjugation₂ hc, ← conjugation₂.conjugation.double,
    ← boundaryGeometry.action.simultaneous_comp, ← boundaryGeometry.action.simultaneous_comp,
    boundaryGeometry.carrier.comp_assoc, boundaryGeometry.carrier.comp_assoc, cancel, cancel]
  cases X <;> cases Y <;> change boundaryOps.post (boundaryOps.ident _) (boundaryOps.pre (boundaryOps.ident _) f) = f <;>
    erw [boundaryGeometry.action.pre_ident,boundaryGeometry.action.ident]

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
