module

public import Wormholes.ConjugateBoundaryIsomorphism

/-!
# Transport of 𝒯̂ along a change of conjugation on the source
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
open Filter Topology

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection}
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) {A C : Obj}

/-- Change both ends of a conjugated bordism by the new comparisons. -/
def reframe (q : ∀ A, boundaryOps.Iso (bordisms.bar A) (bordisms.bar A)) (f : bordisms.Hom A C) :
    bordisms.Hom (bordisms.bar A) (bordisms.bar C) :=
  boundaryOps.post (q C) (boundaryOps.pre (q A) (conjugation₁.conj f))

variable (q : ∀ A, boundaryOps.Iso (bordisms.bar A) (bordisms.bar A))
    (q' : ∀ A, boundaryOps.Iso (bordisms.bar (bordisms.bar A)) (bordisms.bar (bordisms.bar A)))
    (hq : ∀ A, ConjugateOnCylinders (q A) (q' A))

def transported (A : Obj) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A) :=
  (conjugation₂.𝒯 𝒵 A).trans (𝒵.map (q A))

theorem transported_natural (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (reframe q f) (conjugation₂.transported 𝒵 q A x) =
      conjugation₂.transported 𝒵 q C (𝒵.evolution.op f x) := by
  change 𝒵.evolution.op (boundaryOps.post (q C) (boundaryOps.pre (q A) (conjugation₁.conj f))) (𝒵.map (q A)
    (conjugation₂.𝒯 𝒵 A x)) =
    𝒵.map (q C) (conjugation₂.𝒯 𝒵 C (𝒵.evolution.op f x))
  erw [𝒵.post,𝒵.pre_apply,conjugation₂.natural]

include hq

theorem transported_square (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.transported 𝒵 q (bordisms.bar A) (conjugation₂.transported 𝒵 q A x) =
      𝒵.map (boundaryOps.comp (q (bordisms.bar A)) (boundaryOps.comp (q' A)
        (conjugation₂.hermitianStructure.doubleConjugation A))) x := by
  change 𝒵.map (q (bordisms.bar A)) (conjugation₂.𝒯 𝒵 (bordisms.bar A) (𝒵.map (q A) (conjugation₂.𝒯 𝒵 A x))) = _
  rw [conjugation₂.𝒯_natural_of_conjugateOnCylinders 𝒵 _ _ (hq A),conjugation₂.square,𝒵.comp,𝒵.comp]

/-- The coherence square for a change of involution yields literal
involutivity in any dimension, even for nonconstant cylinders. -/
theorem transported_strict (e : ∀ A, A = bordisms.bar (bordisms.bar A))
    (he : ∀ A, boundaryOps.comp (q (bordisms.bar A)) (boundaryOps.comp (q' A)
      (conjugation₂.hermitianStructure.doubleConjugation A)) = equalityIso (e A))
    (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.transported 𝒵 q (bordisms.bar A) (conjugation₂.transported 𝒵 q A x) =
      (e A ▸ x : 𝒵.evolution.stateSpace (bordisms.bar (bordisms.bar A))) := by
  rw [conjugation₂.transported_square 𝒵 q q' hq,he,map_equality]

end ConjugationConvention

end Wormholes.Bordisms
