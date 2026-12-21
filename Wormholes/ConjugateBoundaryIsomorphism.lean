module

public import Wormholes.BordismConjugationConvention
public import Wormholes.QFTPrecomposition

/-!
# The square of 𝓡̂ 𝒯̂_A when 𝓡 is given (footnote 27)

The universal antiunitary is 𝒯̂_A of (4.11). A unitary isomorphism
𝓡 : Ā → A, when given, yields an antiunitary on ℋ̃_A. Only if 𝓡 is
the identity on points do we call this a time-reversal symmetry.

In computing the square we retain the identification A → Ā̄. It
suffices for 𝓡′ : Ā̄ → Ā to agree with the conjugate of 𝓡 on
positive cylinders in the sense of `ConjugateOnCylinders`. This
condition on bordisms implies the needed operator identity by (4.8).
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

/-- For each t > 0, the conjugate of u ∘ C_A(t) is v ∘ C_{Ā}(t).
This condition suffices even if the action on cylinders is not faithful. -/
def ConjugateOnCylinders (u : boundaryOps.Iso A C) (v : boundaryOps.Iso (bordisms.bar A) (bordisms.bar C)) :
    Prop :=
  ∀ t : ℝ, 0 < t → conjugation₁.conj (boundaryOps.post u (cylinders.cyl A t)) = boundaryOps.post v
    (cylinders.cyl (bordisms.bar A) t)

theorem 𝒯_natural_of_conjugateOnCylinders (u : boundaryOps.Iso A C) (v : boundaryOps.Iso (bordisms.bar A)
    (bordisms.bar C))
    (hv : ConjugateOnCylinders u v) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝒯 𝒵 C (𝒵.map u x) = 𝒵.map v (conjugation₂.𝒯 𝒵 A x) := by
  have h₁ := (conjugation₂.𝒯 𝒵 C).continuous.continuousAt.tendsto.comp
    ((𝒵.map u).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x))
  have h₂ := (𝒵.map v).continuous.continuousAt.tendsto.comp
    (𝒵.evolution.nondegenerate (bordisms.bar A) (conjugation₂.𝒯 𝒵 A x))
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 𝒵.map v (𝒵.evolution.op (cylinders.cyl (bordisms.bar A) t) (conjugation₂.𝒯 𝒵 A x)) =
    conjugation₂.𝒯 𝒵 C (𝒵.map u (𝒵.evolution.op (cylinders.cyl A t) x))
  erw [← 𝒵.post,← 𝒵.post,← hv t ht',conjugation₂.natural]

/-- The operator 𝓡̂ 𝒯̂_A, conditional on 𝓡. -/
def 𝓡𝒯 (𝓡 : boundaryOps.Iso (bordisms.bar A) A) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A :=
  (conjugation₂.𝒯 𝒵 A).trans (𝒵.map 𝓡)

theorem 𝓡𝒯_square (𝓡 : boundaryOps.Iso (bordisms.bar A) A)
    (𝓡' : boundaryOps.Iso (bordisms.bar (bordisms.bar A)) (bordisms.bar A)) (hr : ConjugateOnCylinders 𝓡 𝓡')
      (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝓡𝒯 𝒵 𝓡 (conjugation₂.𝓡𝒯 𝒵 𝓡 x) =
      𝒵.map (boundaryOps.comp 𝓡 (boundaryOps.comp 𝓡' (conjugation₂.hermitianStructure.doubleConjugation A)))
        x := by
  change 𝒵.map 𝓡 (conjugation₂.𝒯 𝒵 A (𝒵.map 𝓡 (conjugation₂.𝒯 𝒵 A x))) = _
  rw [conjugation₂.𝒯_natural_of_conjugateOnCylinders 𝒵 𝓡 𝓡' hr,conjugation₂.square,𝒵.comp,𝒵.comp]

theorem 𝓡𝒯_square_of_id (𝓡 : boundaryOps.Iso (bordisms.bar A) A)
    (𝓡' : boundaryOps.Iso (bordisms.bar (bordisms.bar A)) (bordisms.bar A)) (hr : ConjugateOnCylinders 𝓡 𝓡')
    (hs : boundaryOps.comp 𝓡 (boundaryOps.comp 𝓡' (conjugation₂.hermitianStructure.doubleConjugation A)) =
      boundaryOps.ident A) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝓡𝒯 𝒵 𝓡 (conjugation₂.𝓡𝒯 𝒵 𝓡 x) = x := by
  rw [conjugation₂.𝓡𝒯_square 𝒵 𝓡 𝓡' hr,hs,𝒵.ident]

theorem 𝓡𝒯_square_of_twist (𝓡 : boundaryOps.Iso (bordisms.bar A) A)
    (𝓡' : boundaryOps.Iso (bordisms.bar (bordisms.bar A)) (bordisms.bar A)) (hr : ConjugateOnCylinders 𝓡 𝓡')
    (hs : boundaryOps.comp 𝓡 (boundaryOps.comp 𝓡' (conjugation₂.hermitianStructure.doubleConjugation A)) =
      boundaryOps.twist A) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝓡𝒯 𝒵 𝓡 (conjugation₂.𝓡𝒯 𝒵 𝓡 x) = (𝒵.grade A).parity x := by
  rw [conjugation₂.𝓡𝒯_square 𝒵 𝓡 𝓡' hr,hs]
  exact 𝒵.spin_statistics conjugation₂.diagrams.laws.toGluingIdentities boundaryGeometry.twistLaws A x

end ConjugationConvention

end Wormholes.Bordisms
