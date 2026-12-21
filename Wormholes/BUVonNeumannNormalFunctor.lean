module

public import Wormholes.BUVonNeumannNormality
public import WStar.NormalRestriction

/-!
# The extension is a normal functor

The normal map on the fully faithful image gives normality for
the original double-commutant preduals.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology WStar.HomNorm

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {𝒵 : BordismDaggerFunctor bordisms C} {A B E V : Obj}

variable {targetStructure : WStar.Presentation C} (h : 𝒵.OperatorNormBound partitionFunction traceFolds)
  (n : 𝒵.Nondegenerate targetStructure cylinders)


open scoped CBUvN
universe w

attribute [local irreducible] CBU.presentation CBU.embedding

theorem normalOn_vNExtension :
    CBU.presentation.{w}.NormalOn targetStructure CBU.embedding.{w} (vNExtension h n) := by
  intro X Y
  exact normal_on_embedding.{w} h n X Y

theorem normal_vNExtension : CBU.vNPresentation.Normal targetStructure (vNExtension h n) :=
  (normalOn_vNExtension.{0} h n).normal CBU.normal_embedding

end Wormholes.TracePairingData.BordismDaggerFunctor
