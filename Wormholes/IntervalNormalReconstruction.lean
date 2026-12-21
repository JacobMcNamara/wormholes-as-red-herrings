module

public import Wormholes.IntervalNormalHermitianStructure
public import Wormholes.IntervalNormalContractions
public import Wormholes.IntervalNormalKetIdentities

/-!
# Reconstruction using the coherent involutive normal conjugation
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

def normalSystem : ConjugationConvention normalGeometry where
  hermitianStructure := normalHermitianStructure
  double _ := rfl
  conjugation := normalLaws
  composition f g := normalComposition f g
  ketLaws := normalKetLaws
  closure := normalClosure
  cross := normalCross
  cylinderContractions := normalContractions

theorem normalEquality (A : SignedPoints) :
    normalSystem.hermitianStructure.doubleConjugation A =
      ConjugationConvention.equalityIso (boundaryOps := normalOps) (SignedPoints.bar_bar A).symm :=
  doubleConjugation_eq A

/-- The full marked reconstruction applies to every partition function
for the interval source, with no assumption that its states are even. -/
theorem reconstruction (partitionFunction : PartitionFunction source.reflection) :
    ∃ (𝒵₂ : FunctorialQFT.{1} normalOps partitionFunction)
      (T : ∀ A : SignedPoints, 𝒵₂.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₂.evolution.stateSpace A.bar),
      (∀ {A B : SignedPoints} (f : source.Hom A B) (x : 𝒵₂.evolution.stateSpace A),
        𝒵₂.evolution.op (barMap f) (T A x) = T B (𝒵₂.evolution.op f x)) ∧
      ∀ A (x : 𝒵₂.evolution.stateSpace A), T A.bar (T A x) = ((SignedPoints.bar_bar A).symm ▸ x :
        𝒵₂.evolution.stateSpace A.bar.bar) :=
  normalSystem.existence_strict partitionFunction (fun A => (SignedPoints.bar_bar A).symm) normalEquality

variable {partitionFunction : PartitionFunction source.reflection}
  (𝒵₁ : FunctorialQFT.{h} normalOps partitionFunction)

theorem strict_square (A : SignedPoints) (x : 𝒵₁.evolution.stateSpace A) :
    normalSystem.𝒯 𝒵₁ A.bar (normalSystem.𝒯 𝒵₁ A x) =
      ((SignedPoints.bar_bar A).symm ▸ x : 𝒵₁.evolution.stateSpace A.bar.bar) :=
  normalSystem.square_strict 𝒵₁ (fun A => (SignedPoints.bar_bar A).symm) normalEquality A x

theorem spin_statistics (A : SignedPoints) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.map (normalOps.twist A) x = (𝒵₁.grade A).parity x :=
  𝒵₁.spin_statistics normalSystem.diagrams.laws.toGluingIdentities normalGeometry.twistLaws A x

theorem normalUniqueness (𝒵₁' : FunctorialQFT.{h'} normalOps partitionFunction) :
    ∃ e : 𝒵₁.Iso 𝒵₁', ∀ (A : SignedPoints) (x : 𝒵₁.evolution.stateSpace A),
      e.val A.bar (normalSystem.𝒯 𝒵₁ A x) = normalSystem.𝒯 𝒵₁' A (e.val A x) := by
  obtain ⟨e⟩ := normalSystem.uniqueness 𝒵₁ 𝒵₁'
  exact ⟨e,normalSystem.iso_𝒯 𝒵₁ 𝒵₁' e⟩

theorem normalInvariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : source.Hom source.empty A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  normalSystem.invariance 𝒵₁

end Wormholes.PinPair.IntervalModel.NormalConjugation
