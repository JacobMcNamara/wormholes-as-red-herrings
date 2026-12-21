module

public import Wormholes.GramMatch

/-!
# Scalar products through a simple sector

When one matrix product is scalar, comparison of the trace determines
the corresponding source scalar by Schur's lemma. The target dimension
is required to agree and be positive. The two decompositions of the source are arbitrary.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

open Matrix

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} {I J : Type*} [Fintype I] [Fintype J]

namespace GramMatch

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {x : X.HSProjector}
  {s : Set (MatrixMorphismPair X Y I J)}

theorem scalar (h : GramMatch x s) [DecidableEq J] (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders) (y : Y.HSProjector) (hy : Y.IsMinimal)
    (resolution : sectors.Resolution X) (V : sectors.SectorDecomposition Y)
    (hcard : Fintype.card J = Fintype.card (V.Ix cylinders)) (hpos : 0 < Fintype.card J)
    (p q : MatrixMorphismPair X Y I J) (hp : p ∈ s) (hq : q ∈ s)
    (c : ℂ) (hc : p.1 * q.1ᴴ = c • (1 : Matrix J J ℂ)) :
    imageDagger partitionFunction traceFolds q.2 ≫ p.2 = c • 𝟙 Y := by
  obtain ⟨b,hb⟩ := ProjectorImage.scalar_end cylinders hy (imageDagger partitionFunction traceFolds q.2 ≫ p.2)
  have he := h.operator cylinders hi y resolution V q p hq hp
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (resolution.decomposition.operator cylinders V q.2)ᴴ,
    hc, ← resolution.decomposition.operator_dagger cylinders V, ← V.operator_comp cylinders
      resolution.decomposition V, hb,
    map_smul, Matrix.trace_smul, Matrix.trace_smul, V.operator_id, Matrix.trace_one,
    Matrix.trace_one, ← hcard, smul_eq_mul, smul_eq_mul] at he
  have hn : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hb, mul_right_cancel₀ hn he]

theorem operator_scalar (h : GramMatch x s) [DecidableEq J] (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders) (y : Y.HSProjector) (hy : Y.IsMinimal)
    (resolution : sectors.Resolution X) (V : sectors.SectorDecomposition Y)
    (hcard : Fintype.card J = Fintype.card (V.Ix cylinders)) (hpos : 0 < Fintype.card J)
    (p q : MatrixMorphismPair X Y I J) (hp : p ∈ s) (hq : q ∈ s)
    (c : ℂ) (hc : p.1 * q.1ᴴ = c • (1 : Matrix J J ℂ)) :
    letI : DecidableEq (V.Ix cylinders) := fun _ _ => Classical.propDecidable _
    resolution.decomposition.operator cylinders V p.2 * (resolution.decomposition.operator cylinders V q.2)ᴴ =
      c • 1 := by
  rw [← resolution.decomposition.operator_dagger cylinders V, ← V.operator_comp cylinders
    resolution.decomposition V,
    h.scalar cylinders hi y hy resolution V hcard hpos p q hp hq c hc, map_smul, V.operator_id]
  congr!

end GramMatch
end Wormholes.TracePairingData
