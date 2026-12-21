module

public import Wormholes.TensoratorComponents

/-!
# Equivalence between the two associativity tests

A coefficient with mismatched simple labels vanishes even when the
vector-coordinate number lies in both ranges. For matching labels the
coordinate transported by equality has exactly its original value.
Consequently the scalar equations are equivalent to arrow equalities.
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

variable (tensorators : symmetricLaws.TensoratorMatrices sectors)

theorem pathL_scalar (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (q : symmetricLaws.RightPaths sectors i j k) (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel
      sectors i j k q)) :
    sectors.scalar cylinders ((symmetricLaws.pathL sectors tensorators i j k a b c (symmetricLaws.rightLabel
      sectors i j k q) z ≫
      (symmetricLaws.assocSector sectors i j k).hom) ≫ (symmetricLaws.rightDecomposition sectors i j k).retr q) =
      ∑ p : symmetricLaws.LeftPaths sectors i j k, if hz : z.val < sectors.d cylinders (symmetricLaws.leftLabel
        sectors i j k p)
        then ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p.1),
          symmetricLaws.assocMatrix sectors i j k q p * ((symmetricLaws.entryIndex sectors i j p.1 r a b).eval
            tensorators *
            (symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j p.1) k p.2 ⟨z.val,hz⟩
              r c).eval tensorators)
        else 0 := by
  rw [Category.assoc]
  unfold pathL
  refine ((symmetricLaws.leftDecomposition sectors i j k).scalar_map_column cylinders _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : symmetricLaws.rightLabel sectors i j k q = symmetricLaws.leftLabel sectors i j k p
  · have hz : z.val < sectors.d cylinders (symmetricLaws.leftLabel sectors i j k p) :=
      z.isLt.trans_le (congrArg (sectors.d cylinders) h).le
    erw [dite_eq_left h, dite_eq_left hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact mul_comm _ _
  · have hn : symmetricLaws.assocMatrix sectors i j k q p = 0 :=
      symmetricLaws.assocMatrix_zero sectors i j k q p (Ne.symm h)
    erw [dite_eq_right h]
    split <;> simp [hn]

theorem pathR_scalar (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (q : symmetricLaws.RightPaths sectors i j k) (z : FiberIndex cylinders sectors (symmetricLaws.rightLabel
      sectors i j k q)) :
    sectors.scalar cylinders (symmetricLaws.pathR sectors tensorators i j k a b c (symmetricLaws.rightLabel
      sectors i j k q) z ≫
      (symmetricLaws.rightDecomposition sectors i j k).retr q) =
      ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k q.1),
        (symmetricLaws.entryIndex sectors j k q.1 r b c).eval tensorators *
        (symmetricLaws.entryIndex sectors i (symmetricLaws.outputSector sectors j k q.1) q.2 z a r).eval
          tensorators := by
  unfold pathR
  exact (symmetricLaws.rightDecomposition sectors i j k).column_scalar cylinders _ _ q rfl

theorem associates_iff (i j k : sectors.Index) :
    symmetricLaws.Associates sectors tensorators i j k ↔ ∀ q z a b c,
      (symmetricLaws.assocEquation sectors i j k q z a b c).Holds tensorators := by
  constructor
  · intro h q z a b c
    rw [symmetricLaws.assocEquation_iff, ← symmetricLaws.pathL_scalar, ← symmetricLaws.pathR_scalar, h]
  · intro h a b c m z
    apply (symmetricLaws.rightDecomposition sectors i j k).hom_ext_scalar cylinders
    intro q hq
    subst m
    exact (symmetricLaws.pathL_scalar sectors tensorators i j k a b c q z).trans
      (((symmetricLaws.assocEquation_iff sectors i j k q z a b c tensorators).mp (h q z a b c)).trans
        (symmetricLaws.pathR_scalar sectors tensorators i j k a b c q z).symm)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
