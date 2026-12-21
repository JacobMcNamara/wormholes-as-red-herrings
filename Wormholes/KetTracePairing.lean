module

public import Wormholes.FoldedAction

/-!
# Trace pairings in the ket identification

For a group action, the matrix column for a linear combination
of action matrices lies in the span of their columns. Its inner
products with these columns recover the trace pairings. Use the
isometry of (3.31)–(3.32) for the corresponding morphisms.
-/

@[expose] public noncomputable section
open Matrix CategoryTheory
open scoped Classical
namespace Wormholes.CommonCharacter

variable {B E C : Type*} [Group B] [Fintype E] [Fintype C]
  {L : B → Matrix E E ℂ} {R : B → Matrix C C ℂ} (h : CommonCharacter L R)

theorem ket_transfer_mem (A : Matrix C C ℂ) :
    matrixKet (h.transfer A) ∈
      Submodule.span ℂ (Set.range fun g => (matrixKet (L g⁻¹))ᴴᴴ) := by
  let S := Submodule.span ℂ (Set.range fun g => (matrixKet (L g⁻¹))ᴴᴴ)
  have hs (a : Matrix E E ℂ × Matrix C C ℂ) (ha : a ∈ h.diagrams.hom () ()) :
      matrixKet a.1 ∈ S := by
    change a ∈ Submodule.span ℂ (Set.range (fun g => (L g, R g))) at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g,rfl⟩ := ha
      apply Submodule.subset_span
      exact ⟨g⁻¹, by simp⟩
    | zero => exact S.zero_mem
    | add a b _ _ ha hb => exact S.add_mem ha hb
    | smul c a _ ha => exact S.smul_mem c ha
  exact hs _ (h.diagrams.project () () A).property

theorem ket_transfer_trace (A : Matrix C C ℂ) (g : B) :
    ((matrixKet (L g))ᴴ * matrixKet (h.transfer A)).trace = ((R g)ᴴ * A).trace := by
  rw [matrixKet_pairing, h.star_left, h.star_right, Matrix.trace_mul_comm,
    Matrix.trace_mul_comm (R g⁻¹)]
  exact h.diagrams.project_trace () () A (L g⁻¹, R g⁻¹) (h.member g⁻¹)

end Wormholes.CommonCharacter

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem ketMorphism_trace {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (resolution₁ : sectors.Resolution X) (B : sectors.SectorDecomposition Y)
    (resolution₂ : sectors.Resolution (identityProjector partitionFunction traceFolds spatial.empty))
      (T' : sectors.SectorDecomposition (symmetricLaws.prod Y (symmetricLaws.dualObj x)))
    (f g : X ⟶ Y) :
    ((resolution₂.decomposition.operator cylinders T' (symmetricLaws.ketMorphism x y f))ᴴ *
      resolution₂.decomposition.operator cylinders T' (symmetricLaws.ketMorphism x y g)).trace =
    ((resolution₁.decomposition.operator cylinders B f)ᴴ * resolution₁.decomposition.operator cylinders B
      g).trace := by
  rw [resolution₂.operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
    (emptyRep partitionFunction traceFolds spatial)
    (symmetricLaws.prodHSProjector y (symmetricLaws.dualHSProjector x)), resolution₁.operator_pairing cylinders
      (symmetricLaws.integralSectorDimensions sectors) x y,
    symmetricLaws.ketMorphism_ket, symmetricLaws.ketMorphism_ket]
  exact (kets.ketHomUnitary partitionFunction X.obj Y.obj).inner_map_map _ _

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
