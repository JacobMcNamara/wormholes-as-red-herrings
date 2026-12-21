module

public import Wormholes.PowerEval

/-!
# Padding and partial trace on spans of traced pairs

The matrix operations and their supported-arrow counterparts are linear.
Their compatibility on generating permutation pairs therefore extends to
the entire complex span at each tensor degree.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

/-- Padding both coordinates preserves the span of traced pairs. -/
theorem powerPad_span
    (p : MatrixMorphismPair (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i n)
      (Fin n → Fin (sectors.d cylinders i)) (Fin n → Fin (sectors.d cylinders i)))
    (hp : p ∈ Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs) :
    (wordPad (sectors.d cylinders i) n p.1, symmetricLaws.powerPad sectors i n p.2) ∈
      Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i (n + 1)).pairs := by
  let L := (wordPad (sectors.d cylinders i) n).prodMap (symmetricLaws.powerPad sectors i n)
  have hs : Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs ≤
      (Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i (n + 1)).pairs).comap L := by
    apply Submodule.span_le.mpr
    rintro q ⟨σ, rfl⟩
    exact symmetricLaws.powerPad_pair sectors twistLaws i n σ
  exact hs hp

/-- Partial trace on both coordinates preserves the span of traced pairs. -/
theorem powerPartial_span
    (p : MatrixMorphismPair (symmetricLaws.powerObj sectors i (n + 1)) (symmetricLaws.powerObj sectors i (n + 1))
      (Fin (n + 1) → Fin (sectors.d cylinders i)) (Fin (n + 1) → Fin (sectors.d cylinders i)))
    (hp : p ∈ Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i (n + 1)).pairs) :
    (wordPartial (sectors.d cylinders i) n p.1, symmetricLaws.powerPartial sectors i n p.2) ∈
      Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs := by
  let L := (wordPartial (sectors.d cylinders i) n).prodMap (symmetricLaws.powerPartial sectors i n)
  have hs : Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i (n + 1)).pairs ≤
      (Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs).comap L := by
    apply Submodule.span_le.mpr
    rintro q ⟨σ, rfl⟩
    exact symmetricLaws.powerPartial_pair sectors twistLaws i n σ
  exact hs hp

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
