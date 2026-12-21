module

public import Wormholes.TripleRoute
public import Wormholes.FusionOpSwap

/-!
# Triple fusion as an operator on the span of kernel vectors

Insert the output letter, change reference along the triple route, and
remove the three inputs from left to right.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {I J K N O : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors I diagrams) (B' : TensorInsertion symmetricLaws sectors J diagrams)
  (C : TensorInsertion symmetricLaws sectors K diagrams) (D' : TensorInsertion symmetricLaws sectors N diagrams)
  (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector) (l : N.HSProjector)
  (o : O.HSProjector) (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

/-- The operator for a right-associated triple fusion arrow. -/
def tripleOp (f : N ⟶ symmetricLaws.prod I (symmetricLaws.prod J K)) : 𝓥 O →ₗ[ℂ] 𝓥 O :=
  (C.insertionAdjoint k o T).comp ((B'.insertionAdjoint j (symmetricLaws.prodHSProjector k o) T).comp
    ((A.insertionAdjoint i (symmetricLaws.prodHSProjector j (symmetricLaws.prodHSProjector k o)) T).comp
      ((ρ (symmetricLaws.tripleRoute i j k o f)).comp (D'.insertionOp l o T))))

theorem tripleOp_apply (f : N ⟶ symmetricLaws.prod I (symmetricLaws.prod J K)) (x : 𝓥 O) :
    A.tripleOp B' C D' i j k l o T f x =
      C.insertionAdjoint k o T (B'.insertionAdjoint j (symmetricLaws.prodHSProjector k o) T
        (A.insertionAdjoint i (symmetricLaws.prodHSProjector j (symmetricLaws.prodHSProjector k o)) T
          (ρ (symmetricLaws.tripleRoute i j k o f) (D'.insertionOp l o T x)))) := rfl

theorem tripleOp_sum {α : Type*} [Fintype α] (f : α → (N ⟶ symmetricLaws.prod I (symmetricLaws.prod J K))) :
    A.tripleOp B' C D' i j k l o T (∑ a, f a) =
      ∑ a, A.tripleOp B' C D' i j k l o T (f a) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, tripleOp_apply, BoundaryOps.SymmetricLaws.tripleRoute,
    BoundaryOps.SymmetricLaws.fusionRoute, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.tensorHom_sum_left, Preadditive.sum_comp, refOp_sum, map_sum]

theorem tripleOp_smul (z : ℂ) (f : N ⟶ symmetricLaws.prod I (symmetricLaws.prod J K)) :
    A.tripleOp B' C D' i j k l o T (z • f) =
      star z • A.tripleOp B' C D' i j k l o T f := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply, tripleOp_apply, BoundaryOps.SymmetricLaws.tripleRoute,
    BoundaryOps.SymmetricLaws.fusionRoute, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.tensorHom_smul_left, Linear.smul_comp, refOp_smul, map_smul]

theorem tripleOp_zero :
    A.tripleOp B' C D' i j k l o T (0 : N ⟶ symmetricLaws.prod I (symmetricLaws.prod J K)) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [tripleOp_apply, BoundaryOps.SymmetricLaws.tripleRoute,
    BoundaryOps.SymmetricLaws.fusionRoute, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.tensorHom_zero_left, Limits.zero_comp, refOp_zero,
    LinearMap.zero_apply, map_zero]

end Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion
