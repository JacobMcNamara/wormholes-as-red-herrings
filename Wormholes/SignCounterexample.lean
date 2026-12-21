module

public import Wormholes.SignAntiunitarySquare
public import Wormholes.SignContractions
public import Wormholes.SignMonoidal

/-!
# The square of the antiunitary in the sign category

The abstract bordism identities suffice for reconstruction. They give
the action of `ops.double` for the square of 𝒯̂. In this example that
action includes the twist. The one-point calculation rules out
replacing it by the identity while keeping naturality for this conjugation.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData Bordisms
universe h h'

def geometry : ops.BoundaryGeometry.{0} := geometryOf toConjugateKetBoundary

/-- The bordism identities in the sign category, including both
cylinder contractions and the faithful action on signed points. -/
def system : BordismIdentities geometry where
  hermitianStructure := hermitianStructure toConjugateKetBoundary
  twice := twice
  conjugation := conjugation geometry rfl
  composition f g := conj_comp f g
  ketLaws := ketLaws geometry rfl
  closure := closure
  cross := cross_joining
  cylinderContractions := cylinderContractions geometry

theorem no_involutiveAntiunitary (𝒵 : FunctorialQFT.{h} ops partition) : ¬ HasInvolutiveAntiunitary 𝒵 :=
  fun hN => no_prescribed_square system ⟨⟨𝒵,(hasInvolutiveAntiunitary_iff toConjugateKetBoundary 𝒵).mp hN⟩⟩

/-- There is a functorial QFT with the specified partition function.
With this choice of conjugation no such QFT has a natural antiunitary
whose square is the identity under A = Ā̄. The second assertion
holds in every universe of state spaces. -/
theorem separation :
    Nonempty (FunctorialQFT.{1} ops partition) ∧
      ¬ ∃ 𝒵 : FunctorialQFT.{h} ops partition, HasInvolutiveAntiunitary 𝒵 :=
  ⟨system.diagrams.existence partition,fun ⟨𝒵,hN⟩ => no_involutiveAntiunitary 𝒵 hN⟩

theorem no_correction :
    ¬ system.diagrams.HasParityCorrection (system.reconstructedQFT partition) :=
  system.no_parity_correction_of_trace_values partition reflectionIso pointCylinder constant_pointCylinder
    thermal_value (supertrace_value system)

theorem uniqueness (𝒵 : FunctorialQFT.{h} ops partition)
    (𝒵' : FunctorialQFT.{h'} ops partition) : Nonempty (𝒵.Iso 𝒵') :=
  system.diagrams.uniqueness 𝒵 𝒵'

theorem invariance (𝒵 : FunctorialQFT.{h} ops partition) :
    CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : sys.Hom sys.empty A =>
        𝒵.evolution.op f 𝒵.evolution.one))).topologicalClosure = fixedSubspace (𝒵.action A) :=
  system.diagrams.invariance 𝒵

end Wormholes.SignModel
