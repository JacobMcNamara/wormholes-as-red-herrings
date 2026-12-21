module
public import Wormholes.LinearSolutions

/-!
# Finite associativity tests with fixed parameters elsewhere

The finite set of parameter blocks used by a collection of associativity
equations is enlarged by transposition. Patching along this set preserves
all unit and exchange equations.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
  SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The blocks appearing in the selected equations, together with their reverses. -/
def localSectorPairs (s : Finset (symmetricLaws.AssocTest sectors)) : Finset (sectors.Index × sectors.Index) :=
  let b := s.biUnion (fun q => q.val.sectorPairs)
  b ∪ b.image Prod.swap

theorem mem_localSectorPairs_swap (s : Finset (symmetricLaws.AssocTest sectors))
    (ij : sectors.Index × sectors.Index) :
    ij.swap ∈ symmetricLaws.localSectorPairs sectors s ↔ ij ∈ symmetricLaws.localSectorPairs sectors s := by
  have hswap (ij : sectors.Index × sectors.Index) (hij : ij ∈ symmetricLaws.localSectorPairs sectors s) :
      ij.swap ∈ symmetricLaws.localSectorPairs sectors s := by
    rcases Finset.mem_union.mp hij with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨ji, hji, rfl⟩ := Finset.mem_image.mp h
      simpa only [Prod.swap_swap, localSectorPairs] using Finset.mem_union_left
        ((s.biUnion (fun q => q.val.sectorPairs)).image Prod.swap) hji
  exact ⟨fun h => by simpa only [Prod.swap_swap] using hswap ij.swap h, hswap ij⟩

/-- Patching two solutions along any transpose-invariant collection of blocks
preserves every linear constraint. -/
theorem linearSolutions_patch (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (b : Finset (sectors.Index × sectors.Index)) (hb : ∀ ij, ij.swap ∈ b ↔ ij ∈ b)
    (tensorators₁ tensorators₁₀ : symmetricLaws.TensoratorMatrices sectors)
      (hT : tensorators₁ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)
    (h₀ : tensorators₁₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    (fun ij => if ij ∈ b then tensorators₁ ij else tensorators₁₀ ij) ∈ symmetricLaws.linearSolutions sectors
      unitorLaws twistLaws := by
  let tensorators₂ : symmetricLaws.TensoratorMatrices sectors := fun ij => if ij ∈ b then tensorators₁ ij else
    tensorators₁₀ ij
  have he (i j : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i j)
      (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p))
        (a : FiberIndex cylinders sectors i) (c : FiberIndex cylinders sectors j) :
      (symmetricLaws.entryIndex sectors i j p z a c).eval tensorators₂ =
        if (i,j) ∈ b then (symmetricLaws.entryIndex sectors i j p z a c).eval tensorators₁
        else (symmetricLaws.entryIndex sectors i j p z a c).eval tensorators₁₀ := by
    by_cases hij : (i,j) ∈ b <;>
      simp [SectorRepresentatives.TensoratorEntryIndex.eval, entryIndex, tensorators₂, hij]
  refine ⟨?_, ?_, ?_⟩
  · intro i p z a
    rw [symmetricLaws.unitLEquation_iff sectors unitorLaws]
    change (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) i p z (unitBasis cylinders sectors
      spatial) a).eval tensorators₂ = _
    rw [he]
    split
    · exact (symmetricLaws.unitLEquation_iff sectors unitorLaws i p z a tensorators₁).mp (hT.1 i p z a)
    · exact (symmetricLaws.unitLEquation_iff sectors unitorLaws i p z a tensorators₁₀).mp (h₀.1 i p z a)
  · intro i p z a
    rw [symmetricLaws.unitREquation_iff sectors unitorLaws]
    change (symmetricLaws.entryIndex sectors i (sectors.unitIndex spatial) p z a (unitBasis cylinders sectors
      spatial)).eval tensorators₂ = _
    rw [he]
    split
    · exact (symmetricLaws.unitREquation_iff sectors unitorLaws i p z a tensorators₁).mp (hT.2.1 i p z a)
    · exact (symmetricLaws.unitREquation_iff sectors unitorLaws i p z a tensorators₁₀).mp (h₀.2.1 i p z a)
  · intro i j q z a c
    rw [symmetricLaws.swapEquation_iff sectors twistLaws]
    change (∑ p : symmetricLaws.FusionBasisIndex sectors i j, if hz : z.val < sectors.d cylinders
      (symmetricLaws.outputSector sectors i j p) then
      symmetricLaws.swapMatrix sectors i j q p * (symmetricLaws.entryIndex sectors i j p ⟨z.val,hz⟩ a c).eval
        tensorators₂ else 0) =
      symmetricLaws.exchangeSign sectors twistLaws i j * (symmetricLaws.entryIndex sectors j i q z c a).eval
        tensorators₂
    simp_rw [he]
    by_cases hij : (i,j) ∈ b
    · have hji : (j,i) ∈ b := (hb (i,j)).mpr hij
      simpa only [ite_eq_left hij, ite_eq_left hji] using
        (symmetricLaws.swapEquation_iff sectors twistLaws i j q z a c tensorators₁).mp (hT.2.2 i j q z a c)
    · have hji : (j,i) ∉ b := fun h => hij ((hb (i,j)).mp h)
      simpa only [ite_eq_right hij, ite_eq_right hji] using
        (symmetricLaws.swapEquation_iff sectors twistLaws i j q z a c tensorators₁₀).mp (h₀.2.2 i j q z a c)

/-- Finite associativity can be tested by varying only the blocks used by the
selected equations and their transposes, relative to any linear solution. -/
theorem local_associativity (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tensorators₁₀ : symmetricLaws.TensoratorMatrices sectors)
      (h₀ : tensorators₁₀ ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    symmetricLaws.FiniteAssociativity sectors unitorLaws twistLaws ↔
      ∀ s : Finset (symmetricLaws.AssocTest sectors), ∃ T ∈ symmetricLaws.linearSolutions sectors unitorLaws
        twistLaws,
        (∀ q ∈ s, q.val.Holds T) ∧ ∀ ij ∉ symmetricLaws.localSectorPairs sectors s, T ij = tensorators₁₀ ij := by
  constructor
  · intro h s
    obtain ⟨T, hT, hs⟩ := h s
    let tensorators₂ : symmetricLaws.TensoratorMatrices sectors := fun ij =>
      if ij ∈ symmetricLaws.localSectorPairs sectors s then T ij else tensorators₁₀ ij
    refine ⟨tensorators₂, symmetricLaws.linearSolutions_patch sectors unitorLaws twistLaws _
      (symmetricLaws.mem_localSectorPairs_swap sectors s) T tensorators₁₀ hT h₀,
      ?_, fun ij hij => ite_eq_right hij⟩
    intro q hq
    have hv : q.val.value tensorators₂ = q.val.value T := by
      apply SectorRepresentatives.MatrixEquation.value_congr
      intro ij hij
      exact ite_eq_left (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,hij⟩))
    exact hv.trans (hs q hq)
  · intro h s
    obtain ⟨T, hT, hs, _⟩ := h s
    exact ⟨T, hT, hs⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
