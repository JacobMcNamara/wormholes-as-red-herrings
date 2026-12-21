module

public import Wormholes.BUDoubleDagger
public import Wormholes.BUNormal
public import WStar.NormalFunctor

/-!
# The specified preduals of the baby universe category

On the original double commutant take the preduals induced by the
fully faithful embedding as one-term sums with identity support.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

open scoped CBUvN
universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBUvN bordisms partitionFunction traceFolds}

/-- The coefficient preduals with separately normal composition. -/
def presentation : WStar.Presentation (CBU.{w} bordisms partitionFunction traceFolds) where
  hom A B := {
    pre := Predual A B
    eval := (homDual A B).toLinearEquiv
    norm_eval := (homDual A B).norm_map }
  precomp f := continuous_weak_precomp f
  postcomp g := continuous_weak_postcomp g

instance embedding_additive : (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).Additive where
  map_add := by
    intro X Y f g
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl

instance embedding_linear : (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).Linear ℂ where
  map_smul := by
    intro X Y f c
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl

instance embedding_preservesDagger :
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).PreservesDagger where
  map_dagger := embedding_dagger

/-- Coefficient preduals restricted to original labels. -/
def vNPresentation : WStar.Presentation (CBUvN bordisms partitionFunction traceFolds) :=
  presentation.{0}.induced embedding embedding_norm

theorem normal_embedding :
    vNPresentation.Normal presentation (embedding.{0} (bordisms := bordisms) (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)) :=
  presentation.normal_induced _ embedding_norm

end Wormholes.TracePairingData.CBU
