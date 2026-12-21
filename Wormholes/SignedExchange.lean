module

public import Wormholes.SignedUnion
public import Wormholes.ProductExchange
public import Wormholes.ExchangePrefix
public import Wormholes.ExchangeSuffix
public import Wormholes.ExchangePhase
public import Wormholes.HeadHexagon
public import Wormholes.SwapMatrixTrace

/-!
# Exchange within and across the two factors of a signed union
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
variable {symmetricLaws sectors} {s r : Finset sectors.Index} (insertions₁ : symmetricLaws.SectorInsertions
  sectors s) (insertions₂ : symmetricLaws.SectorInsertions sectors r)

variable {twistLaws : boundaryOps.TwistLaws} (χ : insertions₁.PhaseRule twistLaws)
  (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A)
    (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A
    B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : insertions₁.GradedBasis twistLaws) (hb : insertions₂.GradedBasis twistLaws)

attribute [local irreducible] MorphismDiagrams.tensor TensorInsertion.withSuffix TensorInsertion.phase

include hi hs hh in
private theorem dualityTensor (i : sectors.Index) (a : insertions₁.Label) :
    symmetricLaws.DualityTensorIdentity (insertions₁.hsProjector a) (repHSProjector cylinders sectors i) :=
  symmetricLaws.dualityTensorIdentity_of_cylinder _ _ hi hh (fun b => hs _ b _)

include ha hb
theorem signed_single (i : sectors.Index) (h : i ∈ s ∪ r) (c : FiberIndex cylinders sectors i) :
    ((insertions₁.signedUnion insertions₂ χ hi hs hh).action i h (Pi.single c 1)).SingleCoord := by
  by_cases h₁ : i ∈ s
  · simp only [signedUnion, h₁, ↓reduceDIte]
    exact (insertions₁.action i h₁ _).singleCoord_suffix _ insertions₂.diagrams
      (insertions₂.dualityTensor hi hs hh i) (ha.single i h₁ c)
  · have h₂ := (Finset.mem_union.mp h).resolve_left h₁
    simp only [signedUnion, h₁, ↓reduceDIte]
    apply TensorInsertion.singleCoord_phase
    exact (insertions₂.action i h₂ _).singleCoord_prefix _ insertions₁.diagrams
      (insertions₁.dualityTensor hi hs hh i) (hb.single i h₂ c)

include unitorLaws tri hp in
theorem signed_partialTranspose (i : sectors.Index) (h : i ∈ s ∪ r) (j : sectors.Index) (g : j ∈ s ∪ r)
    (c : FiberIndex cylinders sectors i) (d : FiberIndex cylinders sectors j) (hl : i ∈ s) (hr : j ∉ s) :
    let insertions := insertions₁.signedUnion insertions₂ χ hi hs hh
    (insertions.action i h (Pi.single c 1)).Exchanges (repHSProjector cylinders sectors i)
      (insertions.action j g (Pi.single d 1)) (repHSProjector cylinders sectors j)
        (symmetricLaws.exchangeSign sectors twistLaws i j) := by
  have hj := (Finset.mem_union.mp g).resolve_left hr
  have hx := (insertions₂.action j hj (Pi.single d 1)).independent_exchanges (repHSProjector cylinders sectors j)
    (insertions₁.action i hl (Pi.single c 1)) (repHSProjector cylinders sectors i) unitorLaws
      (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh)
    hi hh (insertions₁.dualityTensor hi hs hh j) (insertions₂.dualityTensor hi hs hh i) (hb.single j hj d)
      (ha.single i hl c)
  simp only [signedUnion, hl, hr, ↓reduceDIte]
  apply TensorInsertion.exchanges_phase_right _ _ _ _ _ _ _ hx (symmetricLaws.exchangeSign_sq sectors twistLaws
    i j)
  intro a
  unfold TensorInsertion.withSuffix
  exact χ.shift j i hl c a.1

include unitorLaws tri hp in
theorem signed_graded : (insertions₁.signedUnion insertions₂ χ hi hs hh).GradedBasis twistLaws where
  orthonormal := insertions₁.signed_orthonormal insertions₂ χ hi hs hh ha.orthonormal hb.orthonormal
  single := insertions₁.signed_single insertions₂ χ hi hs hh ha hb
  exchanges := by
    intro i h j g c d
    by_cases hl : i ∈ s
    · by_cases hr : j ∈ s
      · simp only [signedUnion, hl, hr, ↓reduceDIte]
        apply TensorInsertion.exchanges_withSuffix_of_prefix
        exact TensorInsertion.exchanges_withPrefix _ _ _ _ insertions₂.diagrams
          (insertions₂.dualityTensor hi hs hh i) (insertions₂.dualityTensor hi hs hh j) hp (ha.exchanges i
            hl j hr c d)
      · exact insertions₁.signed_partialTranspose insertions₂ χ unitorLaws tri hi hs hp hh ha hb i h j g c
          d hl hr
    · by_cases hr : j ∈ s
      · rw [symmetricLaws.exchangeSign_comm sectors twistLaws i j]
        exact TensorInsertion.exchanges_reverse _ _ _ _ hi (symmetricLaws.exchangeSign_sq sectors twistLaws j i)
          (insertions₁.signed_partialTranspose insertions₂ χ unitorLaws tri hi hs hp hh ha hb j g i h d c hr hl)
      · have h₁ := (Finset.mem_union.mp h).resolve_left hl
        have h₂ := (Finset.mem_union.mp g).resolve_left hr
        simp only [signedUnion, hl, hr, ↓reduceDIte]
        have hx := TensorInsertion.exchanges_withPrefix _ _ _ _ insertions₁.diagrams
          (insertions₁.dualityTensor hi hs hh i) (insertions₁.dualityTensor hi hs hh j) hp (hb.exchanges i
            h₁ j h₂ c d)
        apply TensorInsertion.exchanges_phase _ _ _ _ _ _ _ _ _ _ hx
        intro a
        change χ.value i a.1 * χ.value j a.1 * _ = _ * (χ.value j a.1 * χ.value i a.1)
        ring

end SectorInsertions

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
