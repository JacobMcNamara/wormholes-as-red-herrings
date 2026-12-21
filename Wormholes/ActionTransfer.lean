module

public import Wormholes.TensorCharacter
public import Wormholes.SectorDecompositionTrace

/-!
# Transfer of a supported endomorphism against a traced action

The coefficients of its projection onto the group algebra are
the original regular scalar products. In particular the trace tests
are independent of the resolution.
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

variable {X : ProjectorImage bordisms partitionFunction traceFolds}
  {B I : Type*} [Group B] [Fintype I] {M : MatrixAction B I}
  (a : X.TracedAction M) (resolution : sectors.Resolution X)

/-- Restrict the group character transfer to supported endomorphisms. -/
def actionTransfer : (X ⟶ X) →ₗ[ℂ] Matrix I I ℂ :=
  ((a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer).comp
    (resolution.decomposition.operator cylinders resolution.decomposition)

theorem actionTransfer_group (g : B) : symmetricLaws.actionTransfer sectors a resolution (a.act g) = M.mat g :=
  (a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer_apply g

theorem actionTransfer_id : symmetricLaws.actionTransfer sectors a resolution (𝟙 X) = 1 := by
  rw [← a.one, symmetricLaws.actionTransfer_group, M.one]

theorem actionTransfer_dagger (f : X ⟶ X) :
    symmetricLaws.actionTransfer sectors a resolution (imageDagger partitionFunction traceFolds f) =
      (symmetricLaws.actionTransfer sectors a resolution f)ᴴ := by
  simp only [actionTransfer, LinearMap.comp_apply, resolution.decomposition.operator_dagger,
    CommonCharacter.transfer_star]

theorem actionTransfer_left (g : B) (f : X ⟶ X) :
    symmetricLaws.actionTransfer sectors a resolution (f ≫ a.act g) = M.mat g * symmetricLaws.actionTransfer
      sectors a resolution f := by
  simp only [actionTransfer, LinearMap.comp_apply, resolution.decomposition.operator_comp cylinders
    resolution.decomposition]
  exact (a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer_left g _

theorem actionTransfer_right (g : B) (f : X ⟶ X) :
    symmetricLaws.actionTransfer sectors a resolution (a.act g ≫ f) = symmetricLaws.actionTransfer sectors
      a resolution f * M.mat g := by
  simp only [actionTransfer, LinearMap.comp_apply, resolution.decomposition.operator_comp cylinders
    resolution.decomposition]
  exact (a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer_right g _

theorem actionTransfer_trace (f : X ⟶ X) :
    (symmetricLaws.actionTransfer sectors a resolution f).trace = inner ℂ a.hsProjector.ket
      (a.hsProjector.outKet f) :=
  ((a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer_trace _).trans
    (resolution.trace_operator cylinders (symmetricLaws.integralSectorDimensions sectors) f _
      a.hsProjector.eq).symm

theorem actionTransfer_pairing (f : X ⟶ X) (g : B) :
    (symmetricLaws.actionTransfer sectors a resolution f * M.mat g).trace =
      inner ℂ (a.hsProjector.outKet (a.act g⁻¹)) (a.hsProjector.outKet f) := by
  rw [← symmetricLaws.actionTransfer_right, ← resolution.operator_pairing cylinders
    (symmetricLaws.integralSectorDimensions sectors) a.hsProjector
    a.hsProjector resolution.decomposition, ← resolution.decomposition.operator_dagger cylinders
      resolution.decomposition, a.dagger, inv_inv,
    Matrix.trace_mul_comm (resolution.decomposition.operator cylinders resolution.decomposition (a.act g)),
    ← resolution.decomposition.operator_comp cylinders resolution.decomposition resolution.decomposition]
  exact (a.character cylinders resolution (symmetricLaws.integralSectorDimensions sectors)).transfer_trace _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
