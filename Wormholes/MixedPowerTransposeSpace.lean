module

public import Wormholes.DualizeTensorFactorEvaluation
public import Wormholes.TensorInsertion

/-!
# The oriented move preserves the diagram image at every degree
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams

def mixedPowerTransposeLinear (e : ℂ) (d a b n m : ℕ) :
    Matrix (MixedPowerBasisIndex d (a,n+1)) (MixedPowerBasisIndex d (b,m)) ℂ →ₗ[ℂ]
    Matrix (MixedPowerBasisIndex d (a,n)) (MixedPowerBasisIndex d (b+1,m)) ℂ where
  toFun := mixedPowerTranspose e d a b n m
  map_add' M N := by
    funext x y
    exact mul_add _ _ _
  map_smul' c M := by
    funext x y
    exact mul_left_comm _ _ _

theorem mixedPowerTranspose_mem (a b n m : ℕ)
    (M : Matrix (MixedPowerBasisIndex (sectors.d cylinders i) (a,n+1))
      (MixedPowerBasisIndex (sectors.d cylinders i) (b,m)) ℂ)
    (hm : M ∈ (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).matrixSpace
      (a,n+1) (b,m)) :
    mixedPowerTranspose (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a b n m M ∈
      (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).matrixSpace (a,n)
        (b+1,m) := by
  let L := symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh
  let T := symmetricLaws.mixedPowerResolution sectors i
  obtain ⟨f,rfl⟩ := (L.eval_mem_iff cylinders (symmetricLaws.integralSectorDimensions sectors) T (a,n+1)
    (b,m) M).mp
    ((L.mem_matrixSpace _ _ M).mp hm)
  rw [symmetricLaws.dualizeTensorFactor_eval sectors unitorLaws twistLaws i tri hi hc hp hh T a b n m]
  exact L.eval_mem cylinders (symmetricLaws.integralSectorDimensions sectors) T _ _ _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
