module

public import Wormholes.SectorFlip
public import Wormholes.UnitOccurrence

/-!
# Explicit left unit tensorator blocks

The left unit product has a unique occurrence, labeled by the other input.
Relabeling the standard coordinates and multiplying by the norm-one unitor
coefficient gives the required unitary block.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

def normOneScalarUnitary (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (hc : ‖c‖ = 1) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ E c (by
    intro h
    simp [h] at hc)
  norm_map' x := by
    change ‖c • x‖ = ‖x‖
    rw [norm_smul, hc, one_mul]

namespace TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws)

/-- Delete the unique unit input coordinate and retain the vector coordinate
in the unique output occurrence. -/
def leftUnitIndexEquiv (i : sectors.Index) :
    sectors.InputIndex cylinders (sectors.unitIndex spatial) i ≃
      sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing (sectors.unitIndex spatial) i := by
  let p₀ := (symmetricLaws.unitLPiecesUnique sectors unitorLaws i).default
  exact
    { toFun := fun ab => ⟨p₀, ⟨ab.2.val, by
        simpa only [symmetricLaws.unitL_label sectors unitorLaws i] using ab.2.isLt⟩⟩
      invFun := fun pz => (unitBasis cylinders sectors spatial, ⟨pz.2.val, by
        simpa only [symmetricLaws.unitL_label sectors unitorLaws i] using pz.2.isLt⟩)
      left_inv := by
        intro ab
        apply Prod.ext
        · exact (unitBasis_unique sectors ab.1).symm
        · rfl
      right_inv := by
        rintro ⟨p,z⟩
        have hp : p = p₀ := (symmetricLaws.unitLPiecesUnique sectors unitorLaws i).uniq p
        subst p
        rfl }

/-- The unitary left unit block with its prescribed source coefficient. -/
def leftBlock (i : sectors.Index) : symmetricLaws.Tensorator sectors (sectors.unitIndex spatial) i := by
  let p₀ := (symmetricLaws.unitLPiecesUnique sectors unitorLaws i).default
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (symmetricLaws.leftUnitIndexEquiv sectors unitorLaws i)).trans
    (normOneScalarUnitary (symmetricLaws.TensoratorCodomain sectors (sectors.unitIndex spatial) i)
      (symmetricLaws.unitLMatrix sectors unitorLaws i p₀ ())
      (symmetricLaws.unitLMatrix_norm sectors unitorLaws i p₀))

/-- Every standard input vector has exactly the left unit equation's
prescribed output coordinates. -/
theorem leftBlock_apply (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex
    spatial) i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p))
      (a : FiberIndex cylinders sectors i) :
    symmetricLaws.leftBlock sectors unitorLaws i (EuclideanSpace.single (unitBasis cylinders sectors spatial,
      a) 1) ⟨p,z⟩ =
      if z.val = a.val then symmetricLaws.unitLMatrix sectors unitorLaws i p () else 0 := by
  let p₀ := (symmetricLaws.unitLPiecesUnique sectors unitorLaws i).default
  have hp : p = p₀ := (symmetricLaws.unitLPiecesUnique sectors unitorLaws i).uniq p
  subst p
  have hi : (⟨p₀,z⟩ : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing
      (sectors.unitIndex spatial) i) = symmetricLaws.leftUnitIndexEquiv sectors unitorLaws i
        (unitBasis cylinders sectors spatial,a) ↔
      z.val = a.val := by
    constructor
    · intro h
      exact congrArg (fun v => v.2.val) h
    · intro h
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        exact Fin.ext h
  change (symmetricLaws.unitLMatrix sectors unitorLaws i p₀ () •
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (symmetricLaws.leftUnitIndexEquiv sectors unitorLaws i)
      (EuclideanSpace.single (unitBasis cylinders sectors spatial,a) 1)) ⟨p₀,z⟩ = _
  rw [EuclideanSpace.piLpCongrLeft_single]
  change symmetricLaws.unitLMatrix sectors unitorLaws i p₀ () *
    (EuclideanSpace.single (symmetricLaws.leftUnitIndexEquiv sectors unitorLaws i (unitBasis cylinders sectors
      spatial,a)) 1)
      ⟨p₀,z⟩ = _
  simp only [PiLp.single_apply, hi]
  split_ifs <;> simp

end TracePairingData.BoundaryOps.SymmetricLaws
end Wormholes
