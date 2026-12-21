module

public import Wormholes.MixedPowers

/-!
# Inverse to Frobenius reciprocity and a matrix product

First identify Hom(O ⊔ V̄, X) with Hom(O, V ⊔ X). In the matrix
product corresponding to f ∘ h and g ⊔ 1_{V̄}, where h ∶ O ⊔ V̄ → O,
we can instead use f and (g ⊔ 1_{V̄}) ∘ h†. Both morphisms now have
domain O.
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

variable {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)

def undoDualizeFirstOutput (g : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ X) : O ⟶
    symmetricLaws.prod V X :=
  (symmetricLaws.dualizeRightOutputEquiv o x v).symm g ≫ (symmetricLaws.swapIso v x).inv

theorem dualizeFirstOutput_undoDualizeFirstOutput (g : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ X) :
    symmetricLaws.dualizeFirstOutput x v o (symmetricLaws.undoDualizeFirstOutput x v o g) = g := by
  simp only [dualizeFirstOutput, undoDualizeFirstOutput, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LinearEquiv.apply_symm_apply]

theorem undoDualizeFirstOutput_dualizeFirstOutput (f : O ⟶ symmetricLaws.prod V X) :
    symmetricLaws.undoDualizeFirstOutput x v o (symmetricLaws.dualizeFirstOutput x v o f) = f := by
  simp only [dualizeFirstOutput, undoDualizeFirstOutput, LinearEquiv.symm_apply_apply, Category.assoc,
    Iso.hom_inv_id,
    Category.comp_id]

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (resolution :
  sectors.Resolution X)
  (targetResolution : sectors.Resolution (symmetricLaws.prod Y (symmetricLaws.dualObj v))) (resolution₀ :
    sectors.Resolution O)
  (sourceResolution : sectors.Resolution (symmetricLaws.prod O (symmetricLaws.dualObj v)))

open Matrix

theorem fixed_source_product (h : symmetricLaws.prod O (symmetricLaws.dualObj v) ⟶ O)
    (f : O ⟶ X) (g : O ⟶ Y) :
    sourceResolution.decomposition.operator cylinders resolution.decomposition (h ≫ f) *
        (sourceResolution.decomposition.operator cylinders targetResolution.decomposition (symmetricLaws.tensorMap g
          (𝟙 (symmetricLaws.dualObj v))))ᴴ =
      resolution₀.decomposition.operator cylinders resolution.decomposition f *
        (resolution₀.decomposition.operator cylinders targetResolution.decomposition
          (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
            v))))ᴴ := by
  rw [sourceResolution.decomposition.operator_comp cylinders resolution₀.decomposition resolution.decomposition,
    resolution₀.decomposition.operator_comp cylinders sourceResolution.decomposition targetResolution.decomposition,
    sourceResolution.decomposition.operator_dagger cylinders resolution₀.decomposition, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
