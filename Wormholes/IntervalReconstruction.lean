module

public import Wormholes.IntervalContractions
public import Wormholes.IntervalSquare

/-!
# Reconstruction for signed intervals with the original conjugation

These diagrams test which conclusions follow from the abstract bordism
identities alone. For this choice of conjugation the theory exists, but
no family of antiunitaries natural for all the intervals squares to 1
under the equality A = Ā̄. The specified isomorphism `ops.double` differs
from that equality by θ_A. The example illustrates why the identification
matters in (4.11). The geometric proof of Theorem 1.1 uses the Pin⁺ convention.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

open Bordisms
universe h h'

/-- The bordism identities, including both cylinder contractions. -/
def system : BordismIdentities geometry where
  hermitianStructure := hermitianStructure toConjugateKetBoundary
  twice := twice
  conjugation := conjugation
  composition f g := conj_comp f g
  ketLaws := ketLaws
  closure := closure
  cross := cross_joining
  cylinderContractions := cylinderContractions

/-- For this partition function a functorial QFT exists. With this
conjugation, naturality and the square 𝒯̂_{Ā} 𝒯̂_A = 1 are incompatible. -/
theorem separation :
    Nonempty (FunctorialQFT.{1} ops partition) ∧
      ¬ ∃ 𝒵 : FunctorialQFT.{h} ops partition, HasInvolutiveAntiunitary 𝒵 :=
  ⟨system.diagrams.existence partition, obstruction.2⟩

theorem no_correction :
    ¬ system.diagrams.HasParityCorrection (system.reconstructedQFT partition) :=
  fun h => no_prescribed_square system ((system.prescribed_square_iff partition).mpr h)

/-- A second proof of the obstruction, using all the bordism identities. -/
theorem no_involutiveAntiunitary_of_identities (𝒵 : FunctorialQFT.{h} ops partition) :
    ¬ HasInvolutiveAntiunitary 𝒵 :=
  fun hN => no_prescribed_square system ⟨⟨𝒵,(hasInvolutiveAntiunitary_iff toConjugateKetBoundary 𝒵).mp hN⟩⟩

theorem uniqueness (𝒵 : FunctorialQFT.{h} ops partition)
    (𝒵' : FunctorialQFT.{h'} ops partition) : Nonempty (𝒵.Iso 𝒵') :=
  system.diagrams.uniqueness 𝒵 𝒵'

theorem invariance (𝒵 : FunctorialQFT.{h} ops partition) :
    CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : sys.Hom sys.empty A =>
        𝒵.evolution.op f 𝒵.evolution.one))).topologicalClosure = fixedSubspace (𝒵.action A) :=
  system.diagrams.invariance 𝒵

end Wormholes.PinPair.IntervalModel
