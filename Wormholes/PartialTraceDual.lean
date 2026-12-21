module

public import Wormholes.DualizeFirstOutput
public import Wormholes.PartialTraceLaws

/-!
# Partial trace over the dual object

By Frobenius reciprocity, f ∶ X → V ⊔ A and g ∶ Y → V ⊔ A
give maps X ⊔ V̄ → A and Y ⊔ V̄ → A. Take the product of the
first with the adjoint of the second and trace over V̄ to recover
g† ∘ f. Tracing over V in f ⊔ 1_V multiplies f by dim V.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V A : ProjectorImage bordisms partitionFunction traceFolds}

/-- Frobenius reciprocity preserves the inner product on morphisms between projector images. -/
theorem dualizeFirstOutput_inner (a : A.HSProjector) (v : V.HSProjector) (x : X.HSProjector)
    (f g : X ⟶ symmetricLaws.prod V A) :
    inner ℂ ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.dualizeFirstOutput a v x f))
      ((symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet
        (symmetricLaws.dualizeFirstOutput a v x g)) =
      inner ℂ (x.outKet f) (x.outKet g) :=
  (symmetricLaws.dualizeRightOutputEquiv_inner x a v (f ≫ (symmetricLaws.swapIso v a).hom)
    (g ≫ (symmetricLaws.swapIso v a).hom)).trans
    (x.outKet_inner_post (symmetricLaws.swapIso v a) (symmetricLaws.swapIso_unitary v a) f g)

/-- Tracing over V̄ recovers g† ∘ f. -/
theorem rightTrace_dualizeFirstOutput (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector)
    (a : A.HSProjector) (f : X ⟶ symmetricLaws.prod V A) (g : Y ⟶ symmetricLaws.prod V A) :
    symmetricLaws.rightTrace x y (symmetricLaws.dualHSProjector v)
      (symmetricLaws.dualizeFirstOutput a v x f ≫ imageDagger partitionFunction traceFolds
        (symmetricLaws.dualizeFirstOutput a v y g)) =
      f ≫ imageDagger partitionFunction traceFolds g := by
  apply x.outKet_inner_ext
  intro h
  rw [symmetricLaws.rightTrace_pairing,
    ← (symmetricLaws.prodHSProjector x (symmetricLaws.dualHSProjector v)).outKet_inner_postcomp
      (symmetricLaws.dualizeFirstOutput a v y g) (symmetricLaws.tensorMap h (𝟙 (symmetricLaws.dualObj v)))
        (symmetricLaws.dualizeFirstOutput a v x f),
    symmetricLaws.dualizeFirstOutput_pre a v y x h g, symmetricLaws.dualizeFirstOutput_inner a v x,
    x.outKet_inner_postcomp g h f]

/-- The trace of 1_V is the squared norm of the Hilbert–Schmidt projector representing V. -/
theorem rightTrace_pad (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) (f : X ⟶ Y) :
    symmetricLaws.rightTrace x y v (symmetricLaws.tensorMap f (𝟙 V)) = (inner ℂ v.ket v.ket) • f := by
  apply x.outKet_inner_ext
  intro d
  rw [symmetricLaws.rightTrace_pairing, symmetricLaws.outKet_tensor, symmetricLaws.outKet_tensor,
    v.outKet_id cylinders,
    x.outKet_smul, inner_smul_right]
  exact (disjointUnion.tensor_inner partitionFunction (x.outKet d) (x.outKet f) v.ket v.ket).trans (mul_comm _ _)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
