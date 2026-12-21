module

public import Wormholes.IntervalNormalEquiv
public import Wormholes.IntervalNormalReconstruction
public import Wormholes.AntiunitaryDetermination
public import Wormholes.IntervalNormalKetComparison

/-!
# The effect of changing the ket bordism on 𝒯̂
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData Bordisms
open scoped Classical

universe h h'
variable {A B C D : SignedPoints}

variable {partitionFunction : PartitionFunction sys.reflection} (𝒵 : FunctorialQFT.{h} ops partitionFunction)

/-- The reconstructed antiunitary in the normal convention is exactly
the transported antiunitary, on the same state spaces and for every Z. -/
theorem canonical_compare (A : SignedPoints) :
    normalSystem.𝒯 (toNormal 𝒵) A = 𝒯 𝒵 A := by
  apply normalSystem.determined (toNormal 𝒵) A
  intro t ht x y
  change 𝒵.evolution.stateSpace A at x
  change 𝒵.evolution.stateSpace A.bar at y
  change inner ℂ y (𝒵.map (changeFrame A)
    (appendixSystem.𝒯 𝒵 A (𝒵.evolution.op (cylinders.cyl A t) x))) =
      inner ℂ (𝒵.tensor A A.bar (HilbertTensor.pure x y))
        (𝒵.evolution.op (source.ketBordism A A (cylinders.cyl A t)) 𝒵.evolution.one)
  obtain ⟨z,rfl⟩ := (𝒵.map (changeFrame A)).surjective y
  have hp := 𝒵.pair (ops.ident A) (changeFrame A) x z
  rw [𝒵.ident] at hp
  erw [ketBordism_compare, 𝒵.post, ← hp, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  exact appendixSystem.coefficient 𝒵 A t ht x z

/-- Explicit intertwining in the direction from the original conjugation
to the new one. The twist is unchanged by this operation. -/
theorem canonical_apply (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    normalSystem.𝒯 (toNormal 𝒵) A x = 𝒵.map (changeFrame A) (system.diagrams.𝒯 𝒵 A x) := by
  rw [canonical_compare]
  rfl

end Wormholes.PinPair.IntervalModel.NormalConjugation
