module

public import Wormholes.DualizedActionEquivariance
public import Wormholes.DualizedPermutationsScalar
public import Wormholes.SimpleMaps
public import Wormholes.GramWeights
public import Wormholes.SimpleTransfer

/-!
# Hom(X^(n+1) ⊔ overline(X^n), X) for a simple object X

For each n apply Frobenius reciprocity to the permutations of
the n+1 factors of X^(n+1). Compare the resulting maps to X
with the corresponding matrices, including their adjoints and
the composites between different values of n.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open Matrix

variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

abbrev excessObj (n : ℕ) :=
  symmetricLaws.prod (symmetricLaws.powerObj sectors i (n+1)) (symmetricLaws.dualObj
    (symmetricLaws.powerHSProjector sectors i n))

abbrev excessIx (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) (n : ℕ) :=
  (Fin (n+1) → Fin (sectors.d cylinders i)) × (Fin n → Fin (sectors.d cylinders i))

def excessAction (n : ℕ) :
    (symmetricLaws.excessObj sectors i n).TracedAction
      ((symmetricLaws.wordAction sectors twistLaws i (n+1)).leftTensor (Fin n → Fin (sectors.d cylinders i))) :=
  symmetricLaws.leftTraced (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (symmetricLaws.dualHSProjector (symmetricLaws.powerHSProjector sectors i n))
    (Fin n → Fin (sectors.d cylinders i)) (by
      rw [symmetricLaws.dualHSProjector_inner, symmetricLaws.powerHSProjector_inner]
      simp)

variable (T : ∀ n, sectors.Resolution (symmetricLaws.excessObj sectors i n)) (resolution :
  sectors.Resolution (sectors.rep i))

theorem excessTarget :
    SimpleTarget (E := withTarget (Fin (sectors.d cylinders i)) (excessIx cylinders sectors i))
      (C := withTarget (resolution.decomposition.Ix cylinders) (fun n => (T n).decomposition.Ix cylinders))
      (fun n => ((symmetricLaws.wordAction sectors twistLaws i (n+1)).leftTensor (Fin n →
        Fin (sectors.d cylinders i))).mat)
      (fun n => (symmetricLaws.excessAction sectors twistLaws i n).matrix cylinders (T n))
      (fun n σ => (symmetricLaws.dualizedTensorPower sectors twistLaws i n σ).1)
      (simpleMaps (symmetricLaws.dualizedTensorPower sectors twistLaws i) cylinders T
        resolution.decomposition) := by
  refine simpleTarget (symmetricLaws.excessAction sectors twistLaws i)
    (symmetricLaws.dualizedTensorPower sectors twistLaws i) cylinders T resolution.decomposition
    (symmetricLaws.integralSectorDimensions sectors) ((sectors.rep i).hsProjector cylinders (sectors.minimal
      i)) (sectors.minimal i) ?_ ?_
    (symmetricLaws.dualizedTensorPower_match sectors twistLaws i) ?_ ?_
  · have he := resolution.card_eq_inner cylinders (symmetricLaws.integralSectorDimensions sectors)
      ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    rw [sectors.repHSProjector_inner cylinders (symmetricLaws.integralSectorDimensions sectors) i] at he
    rw [Fintype.card_fin]
    exact_mod_cast he.symm
  · simpa using sectors.d_pos cylinders i
  · intro n σ τ
    let e := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
    exact ⟨σ * τ, symmetricLaws.dualizedAction_matrix_mul ((sectors.rep i).hsProjector cylinders
      (sectors.minimal i))
        (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.tracedPower sectors twistLaws i (n+1)) e σ τ,
      symmetricLaws.dualizedAction_arrow_comp ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
        (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.tracedPower sectors twistLaws i (n+1)) e σ τ⟩
  · exact fun n => dualizedGradedTensorPower_scalar (symmetricLaws.sign twistLaws sectors i)
      (sectors.d cylinders i) n

abbrev excessDiagrams := (symmetricLaws.excessTarget sectors twistLaws i T resolution).diagrams

theorem excess_transfer (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    (symmetricLaws.excessDiagrams sectors twistLaws i T resolution).transfer none (some n)
      ((T n).decomposition.operator cylinders resolution.decomposition (symmetricLaws.dualizedTensorPower
        sectors twistLaws i n σ).2) =
      dualizedGradedTensorPower (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n σ :=
  (symmetricLaws.excessTarget sectors twistLaws i T resolution).transfer_map n σ

theorem excess_cross (m n : ℕ) (σ : Equiv.Perm (Fin (m+1))) (τ : Equiv.Perm (Fin (n+1))) :
    (symmetricLaws.excessDiagrams sectors twistLaws i T resolution).transfer (some m) (some n)
      ((T n).decomposition.operator cylinders (T m).decomposition
        ((symmetricLaws.dualizedTensorPower sectors twistLaws i n τ).2 ≫ imageDagger partitionFunction
          traceFolds (symmetricLaws.dualizedTensorPower sectors twistLaws i m σ).2)) =
      (dualizedGradedTensorPower (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) m σ)ᴴ *
        dualizedGradedTensorPower (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n τ := by
  rw [(T n).decomposition.operator_comp cylinders resolution.decomposition (T m).decomposition,
    (T m).decomposition.operator_dagger cylinders resolution.decomposition]
  exact (symmetricLaws.excessTarget sectors twistLaws i T resolution).transfer_cross m n σ τ

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
