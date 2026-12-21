module

public import Wormholes.IntervalInvolutiveAntiunitary
public import Wormholes.IntervalOnePointContraction

/-!
# An obstruction to 𝒯̂_{Ā} 𝒯̂_A = 1 for the original interval conjugation
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

universe h

/-- This is a theorem about the finite interval system, with no
classification or comparison of smooth bordisms assumed. -/
theorem no_involutiveAntiunitary (𝒵 : FunctorialQFT.{h} ops partition) : ¬ HasInvolutiveAntiunitary 𝒵 :=
  obstruction_of_contraction OnePointContraction.contraction 𝒵

/-- The partition and obstruction use the same gluing, conjugation,
adjoint, boundary action, and constant cylinders. -/
theorem obstruction :
    partition.ζ = Circles.ζ ∧
      ¬ ∃ 𝒵 : FunctorialQFT.{h} ops partition, HasInvolutiveAntiunitary 𝒵 :=
  ⟨rfl,fun ⟨𝒵,hN⟩ => no_involutiveAntiunitary 𝒵 hN⟩

end Wormholes.PinPair.IntervalModel
