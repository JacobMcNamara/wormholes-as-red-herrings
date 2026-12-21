module

public import Wormholes.ConjugateBoundaryIsomorphism
public import Wormholes.FermionParityPhaseTensor
public import Wormholes.FermionParityPhaseAntiunitary

/-!
# Multiplying 𝒯̂_A on the target by i^F

Appendix A, footnote 61 discusses a phase in the Hermitian structure.
Here we compute on Hilbert spaces. For the even antiunitary 𝒯̂_A,
antilinearity conjugates i to −i, so the two phases cancel
in the square. Throughout this calculation the geometric convention
and the identification with the double conjugate are fixed.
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

open FermionParityPhase

theorem even (hc : ConjugateOnCylinders (boundaryOps.twist A) (boundaryOps.twist (bordisms.bar A)))
    (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.𝒯 𝒵 A ((𝒵.grade A).parity x) = (𝒵.grade (bordisms.bar A)).parity (conjugation₂.𝒯 𝒵 A x) := by
  have h := conjugation₂.𝒯_natural_of_conjugateOnCylinders 𝒵 _ _ hc x
  rw [𝒵.spin_statistics conjugation₂.diagrams.laws.toGluingIdentities boundaryGeometry.twistLaws,
    𝒵.spin_statistics conjugation₂.diagrams.laws.toGluingIdentities boundaryGeometry.twistLaws] at h
  exact h

/-- The antiunitary i^F 𝒯̂_A, with i^F acting on ℋ̃_{Ā}. -/
def phased (A : Obj) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A) :=
  withParityPhase (𝒵.grade (bordisms.bar A)) (conjugation₂.𝒯 𝒵 A)

theorem phased_natural (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (conjugation₁.conj f) (conjugation₂.phased 𝒵 A x) = conjugation₂.phased 𝒵 C
      (𝒵.evolution.op f x) := by
  unfold phased
  rw [withParityPhase_apply,withParityPhase_apply,phase_natural _ (𝒵.grade (bordisms.bar C)) _ (fun y =>
    (𝒵.even_op (conjugation₁.conj f) y).symm),conjugation₂.natural]

/-- The square still acts by the unitary identifying A with Ā̄. -/
theorem phased_square (A : Obj)
    (hc : ConjugateOnCylinders (boundaryOps.twist (bordisms.bar A)) (boundaryOps.twist (bordisms.bar
      (bordisms.bar A)))) (x : 𝒵.evolution.stateSpace A) :
    conjugation₂.phased 𝒵 (bordisms.bar A) (conjugation₂.phased 𝒵 A x) =
      𝒵.map (conjugation₂.hermitianStructure.doubleConjugation A) x := by
  unfold phased
  rw [withParityPhase_apply,withParityPhase_apply,antiunitary_phase _ _ _ (conjugation₂.even 𝒵 hc),
    LinearIsometryEquiv.apply_symm_apply,conjugation₂.square]

end ConjugationConvention

end Wormholes.Bordisms
