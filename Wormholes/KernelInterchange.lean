module

public import Wormholes.FusionCriterion
public import Wormholes.KernelGram
public import Wormholes.KernelCoherence

/-!
# Sufficient tensorator identities directly in the complex state kernel
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

/-- All forward entries commute when tested against arbitrary states. -/
def ForwardCommutes : Prop :=
  ∀ entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors, entryIndex₁.sectorPair ∈ s →
    entryIndex₂.sectorPair ∈ s → ∀ p q : insertions.IndexAtBase,
    insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward ((insertions.pairAt unitorLaws
      entryIndex₂).forward p)) q =
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂).forward ((insertions.pairAt unitorLaws
        entryIndex₁).forward p)) q

def MixedCommutes : Prop :=
  ∀ entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors, entryIndex₁.sectorPair ∈ s →
    entryIndex₂.sectorPair ∈ s → ∀ p q : insertions.IndexAtBase,
    insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁).forward ((insertions.pairAt unitorLaws
      entryIndex₂).backward p)) q =
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂).backward ((insertions.pairAt unitorLaws
        entryIndex₁).forward p)) q

theorem commute_norm (hf : insertions.ForwardCommutes unitorLaws) (hm : insertions.MixedCommutes unitorLaws)
    (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool)
      (he : entryIndex₁.1.sectorPair ∈ s) (hf' : entryIndex₂.1.sectorPair ∈ s) (p : insertions.IndexAtBase) :
    let w := FormRadical.commuteError (insertions.op unitorLaws entryIndex₁)
      (insertions.op unitorLaws entryIndex₂) p
    insertions.form w w = 0 := by
  have h (j : Bool) (a b : insertions.IndexAtBase) :
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₁.1).act false ((insertions.pairAt unitorLaws
        entryIndex₂.1).act j a)) b =
      insertions.overlap ((insertions.pairAt unitorLaws entryIndex₂.1).act j ((insertions.pairAt unitorLaws
        entryIndex₁.1).act false a)) b := by
    cases j
    · exact hf entryIndex₁.1 entryIndex₂.1 he hf' a b
    · exact hm entryIndex₁.1 entryIndex₂.1 he hf' a b
  have hh := (insertions.pairAt unitorLaws entryIndex₁.1).kernel_commute_of_forward (insertions.pairAt
    unitorLaws entryIndex₂.1)
    insertions.resolution (insertions.resolution insertions.empty) h
  apply (FormRadical.commute_iff insertions.form insertions.form_symm insertions.state_positive
    (insertions.op unitorLaws entryIndex₁) (insertions.op unitorLaws entryIndex₂)).mp _ p
  unfold op
  rw [dite_eq_left he, dite_eq_left hf', ← insertions.pairAt_active unitorLaws _ he, ← insertions.pairAt_active
    unitorLaws _ hf']
  exact (insertions.pairAt unitorLaws entryIndex₁.1).coordinate_stateOp_commute (insertions.pairAt unitorLaws
    entryIndex₂.1) insertions.resolution
    (insertions.resolution insertions.empty) hh entryIndex₁.2 entryIndex₂.2

theorem checks_of_kernel
    (hf : insertions.ForwardCommutes unitorLaws) (hm : insertions.MixedCommutes unitorLaws)
    (hg : ∀ b ∈ s, ∀ c d p q, insertions.kernelGram unitorLaws b c d p q)
    (hc : ∀ E : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, E.val.sectorPairs ⊆ s → ∀ p q,
      insertions.kernelCoherence unitorLaws E.val p q) :
    insertions.Checks unitorLaws twistLaws where
  commute := insertions.commute_norm unitorLaws hf hm
  gram b hb c d := insertions.squared_gram unitorLaws b hb c d hm (hg b hb c d)
  coherence E he := insertions.squared_coherence unitorLaws E.val he hf (hc E he)


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
