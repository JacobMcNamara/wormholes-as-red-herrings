module

public import Wormholes.AntiunitaryConjugationChange

/-!
# A presentation in which double conjugation is strictly the identity

Introduce two formal objects `direct A` and `formalConjugate A` over
each A. Their underlying objects in the original category are A and
Ā, respectively. Conjugation exchanges the two formal objects, so
conjugating twice gives the same object by construction. This choice
of presentation requires no isomorphism Ā ≅ A.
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

/-- A boundary specified directly or as a formal conjugate. -/
inductive ConjugationConvention.FormalBoundary (Obj : Type v)
  | direct (A : Obj)
  | formalConjugate (A : Obj)

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

/-- Conjugation on the formal boundaries exchanges `direct A` and `formalConjugate A`. -/
def bar : FormalBoundary Obj → FormalBoundary Obj
  | direct A => formalConjugate A
  | formalConjugate A => direct A

theorem bar_sq (X : FormalBoundary Obj) : X.bar.bar = X := by cases X <;> rfl

/-- The spatial manifold represented by a formal boundary. -/
def underlying (bordisms : Bordisms.{u,v,r} Closed Obj) : FormalBoundary Obj → Obj
  | direct A => A
  | formalConjugate A => bordisms.bar A

/-- Identify the conjugate of the underlying boundary with the underlying
boundary of the formal conjugate. This is the identity on Ā for `direct A`. For
`formalConjugate A` it is the specified identification of Ā̄ with A. -/
def compare (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (X : FormalBoundary Obj) :
    boundaryOps.Iso (bordisms.bar (underlying bordisms X)) (underlying bordisms X.bar) :=
  match X with
  | direct A => boundaryOps.ident (bordisms.bar A)
  | formalConjugate A => boundaryGeometry.action.inv (boundaryOps.double A)

def barHom (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {X Y : FormalBoundary Obj}
    (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y)) : bordisms.Hom (underlying bordisms
      X.bar) (underlying bordisms Y.bar) :=
  boundaryOps.post (compare boundaryGeometry Y) (boundaryOps.pre (compare boundaryGeometry X)
    (conjugation₁.conj f))

theorem barHom_direct {A C : Obj} (f : bordisms.Hom A C) :
    barHom boundaryGeometry (X := direct A) (Y := direct C) f = conjugation₁.conj f := by
  change boundaryOps.post (boundaryOps.ident _) (boundaryOps.pre (boundaryOps.ident _) (conjugation₁.conj f)) = _
  erw [boundaryGeometry.action.pre_ident,boundaryGeometry.action.ident]

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
