module

public import Wormholes.BUCornerGeneration
public import WStar.Generation

/-!
# The embedding of 𝒞_BU^vN generates 𝒞_BU

Present X as the image of a projector on a direct sum of
spatial manifolds. The inclusion into this sum and the summand
inclusions give the resolution of X used in Appendix C.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

theorem summands_isOrthogonalSum (B : BUSum.{w} bordisms partitionFunction traceFolds) :
    WStar.IsOrthogonalSum (includeSummand B) where
  isometry := includeSummand_dagger B
  orthogonal := includeSummand_dagger_ne B
  hom_ext {Y f g} h := by
    apply hom_ext
    apply BUSum.includeSummand_ext (X := B)
    intro i
    exact congrArg (fun k => k.val) (h i)

/-- Regard the projector as a morphism from its image into the ambient sum. -/
def summandResolution (X : CBU.{w} bordisms partitionFunction traceFolds) : WStar.Resolution.{w} embedding
    X where
  Index := X.ambient.Index
  label := X.ambient.summandObject
  sum := inclusion.obj X.ambient
  inclusion := includeSummand X.ambient
  hu := summands_isOrthogonalSum _
  isometry := X.ambientι
  hr := X.ambientι_dagger

theorem embedding_generates :
    WStar.Generates.{w} (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)) :=
  fun X => ⟨summandResolution X⟩

end Wormholes.TracePairingData.CBU
