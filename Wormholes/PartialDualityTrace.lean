module

public import Wormholes.FrobeniusReciprocity
public import Wormholes.DualEndHom
public import Wormholes.SectorDecompositionTrace
public import Wormholes.TensoratorComponents

/-!
# Naturality and the Hilbert–Schmidt pairing under partial duality

Use Frobenius reciprocity to identify Hom(X, Y ⊔ V) with Hom(X ⊔ V̄, Y).
Postcomposition by 1 ⊔ g, for g : V → V, becomes precomposition by
1 ⊔ gᵗ, where gᵗ acts on V̄. This identification preserves the
Hilbert–Schmidt inner product, computed here using the decompositions
into μ-sectors.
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
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

theorem dualizeRightOutputEquiv_natural {X' Y' : ProjectorImage bordisms partitionFunction traceFolds}
    (x' : X'.HSProjector) (y' : Y'.HSProjector)
    (a : X' ⟶ X) (b : X ⟶ symmetricLaws.prod Y V) (f : Y ⟶ Y') (g : V ⟶ V) :
    symmetricLaws.dualizeRightOutputEquiv x' y' v (a ≫ b ≫ symmetricLaws.tensorMap f g) =
      symmetricLaws.tensorMap a (symmetricLaws.dualEndHom v g) ≫ symmetricLaws.dualizeRightOutputEquiv x y
        v b ≫ f := by
  apply (symmetricLaws.prodHSProjector x' (symmetricLaws.dualHSProjector v)).outKet_injective
  rw [symmetricLaws.dualizeRightOutputEquiv_ket, x'.outKet_comp cylinders x, x.outKet_comp cylinders
    (symmetricLaws.prodHSProjector y v),
    (symmetricLaws.prodHSProjector x' (symmetricLaws.dualHSProjector v)).outKet_comp cylinders
      (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)),
    (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet_comp cylinders y,
      symmetricLaws.dualizeRightOutputEquiv_ket]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, symmetricLaws.outKet_tensor, symmetricLaws.dualEndHom_ket]
  exact symmetricLaws.dualizeRightOutput_comp traceFolds (y.outKet f) (v.outKet g) (x'.outKet a) (x.outKet b)

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  (resolution : sectors.Resolution X) (B : sectors.SectorDecomposition (symmetricLaws.prod Y V))
  (resolution' : sectors.Resolution (symmetricLaws.prod X (symmetricLaws.dualObj v)))
    (B' : sectors.SectorDecomposition Y)

theorem dualizeRightOutputEquiv_pairing (f g : X ⟶ symmetricLaws.prod Y V) :
    ((resolution'.decomposition.operator cylinders B' (symmetricLaws.dualizeRightOutputEquiv x y v
      f)).conjTranspose *
      resolution'.decomposition.operator cylinders B' (symmetricLaws.dualizeRightOutputEquiv x y v g)).trace =
    ((resolution.decomposition.operator cylinders B f).conjTranspose * resolution.decomposition.operator
      cylinders B g).trace := by
  rw [resolution'.operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)) y,
    resolution.operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors) x
      (symmetricLaws.prodHSProjector y v), symmetricLaws.dualizeRightOutputEquiv_inner]

/-- The transpose for the trace pairing. Apply inverse partial duality
to g† and take the adjoint of the result. -/
def dualizeRightOutputTranspose (g : Y ⟶ symmetricLaws.prod X (symmetricLaws.dualObj v)) :
    symmetricLaws.prod Y V ⟶ X :=
  imageDagger partitionFunction traceFolds ((symmetricLaws.dualizeRightOutputEquiv x y v).symm
    (imageDagger partitionFunction traceFolds g))

theorem dualizeRightOutputEquiv_trace (f : X ⟶ symmetricLaws.prod Y V) (g : Y ⟶ symmetricLaws.prod X
    (symmetricLaws.dualObj v)) :
    (B'.operator cylinders resolution'.decomposition g * resolution'.decomposition.operator cylinders B'
      (symmetricLaws.dualizeRightOutputEquiv x y v f)).trace =
      (B.operator cylinders resolution.decomposition (symmetricLaws.dualizeRightOutputTranspose x y v g) *
        resolution.decomposition.operator cylinders B f).trace := by
  have h := symmetricLaws.dualizeRightOutputEquiv_pairing x y v resolution B resolution' B'
    ((symmetricLaws.dualizeRightOutputEquiv x y v).symm (imageDagger partitionFunction traceFolds g)) f
  rw [LinearEquiv.apply_symm_apply, B'.operator_dagger cylinders resolution'.decomposition,
    Matrix.conjTranspose_conjTranspose, ← resolution.decomposition.operator_dagger cylinders B] at h
  exact h

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
