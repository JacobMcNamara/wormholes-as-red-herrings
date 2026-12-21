module

public import Wormholes.ReferenceOp
public import Wormholes.InsertionSymmetry

/-!
# Creation and removal on the span of kernel vectors
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {I J K O V : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (j : J.HSProjector)
  (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

namespace TensorInsertion

/-- Insert at the head of the reference object. -/
def insertionOp : 𝓥 J →ₗ[ℂ] 𝓥 (symmetricLaws.prod K J) :=
  (A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).op T

/-- The opposite operation removes the same head. -/
def insertionAdjoint : 𝓥 (symmetricLaws.prod K J) →ₗ[ℂ] 𝓥 J :=
  ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).symm j (symmetricLaws.prodHSProjector k j)).op T

@[simp] theorem insertionOp_vec (p : diagrams.KernelIndex J) :
    A.insertionOp k j T (diagrams.vec cylinders dIntegral T p) = diagrams.vec cylinders dIntegral T
      (A.insertFactor k j p) :=
  AdjointPair.op_vec _ _ _

@[simp] theorem insertionAdjoint_vec (p : diagrams.KernelIndex (symmetricLaws.prod K J)) :
    A.insertionAdjoint k j T (diagrams.vec cylinders dIntegral T p) =
      diagrams.vec cylinders dIntegral T ((A.adjointPair j (symmetricLaws.prodHSProjector k j)
        (𝟙 _)).backward p) :=
  AdjointPair.op_vec _ _ _

theorem insertionOp_exchange (D' : TensorInsertion symmetricLaws sectors I diagrams) (i : I.HSProjector) {e : ℂ}
    (h : A.Exchanges k D' i e) (v : 𝓥 J) :
    ρ (symmetricLaws.headSwap k i j).hom
      (A.insertionOp k (symmetricLaws.prodHSProjector i j) T (D'.insertionOp i j T v)) =
    e • D'.insertionOp i (symmetricLaws.prodHSProjector k j) T (A.insertionOp k j T v) := by
  suffices h1 : (ρ (symmetricLaws.headSwap k i j).hom).comp
      ((A.insertionOp k (symmetricLaws.prodHSProjector i j) T).comp (D'.insertionOp i j T)) =
      e • (D'.insertionOp i (symmetricLaws.prodHSProjector k j) T).comp (A.insertionOp k j T) from
    DFunLike.congr_fun h1 v
  apply vec_ext
  intro p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, insertionOp_vec, refOp_vec]
  exact state_ext (h T j p)

end TensorInsertion

end MorphismDiagrams
end Wormholes.TracePairingData
