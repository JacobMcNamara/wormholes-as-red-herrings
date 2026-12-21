module

public import Wormholes.FusionOp
public import Wormholes.InsertionOperatorExchange

/-!
# Fusion operator linearity and exchange of its inputs
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {I J K O : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}

namespace TensorInsertion

variable (A : TensorInsertion symmetricLaws sectors I diagrams) (D' : TensorInsertion symmetricLaws sectors
  J diagrams)
  (C : TensorInsertion symmetricLaws sectors K diagrams) (i : I.HSProjector) (j : J.HSProjector)
  (k : K.HSProjector) (o : O.HSProjector) (T : ∀ a, sectors.Resolution (Y a))

/-- Fusion operators preserve finite sums of fusion arrows. -/
theorem fusionOp_sum {α : Type*} [Fintype α] (f : α → (K ⟶ symmetricLaws.prod I J)) :
    A.fusionOp D' C i j k o T (∑ p, f p) = ∑ p, A.fusionOp D' C i j k o T (f p) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply, fusionOp_apply, BoundaryOps.SymmetricLaws.fusionRoute,
    BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_sum_left,
    Preadditive.sum_comp, refOp_sum, LinearMap.sum_apply, map_sum]

/-- The dependence of fusion on its arrow is conjugate linear. -/
theorem fusionOp_smul (z : ℂ) (f : K ⟶ symmetricLaws.prod I J) :
    A.fusionOp D' C i j k o T (z • f) = star z • A.fusionOp D' C i j k o T f := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply, fusionOp_apply, BoundaryOps.SymmetricLaws.fusionRoute,
    BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_smul_left,
    Linear.smul_comp, refOp_smul, LinearMap.smul_apply, map_smul]

/-- The zero fusion arrow induces the zero operator. -/
theorem fusionOp_zero :
    A.fusionOp D' C i j k o T (0 : K ⟶ symmetricLaws.prod I J) = 0 := by
  apply LinearMap.ext
  intro v
  simp only [fusionOp_apply, BoundaryOps.SymmetricLaws.fusionRoute,
    BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_zero_left,
    Limits.zero_comp, refOp_zero, LinearMap.zero_apply, map_zero]

end TensorInsertion

namespace OrthonormalInsertions

variable {α β : Type*} [Fintype α] [Fintype β]
  {A : α → TensorInsertion symmetricLaws sectors I diagrams} {B' : β → TensorInsertion symmetricLaws sectors
    J diagrams}
  {i : I.HSProjector} {j : J.HSProjector}
  (h : OrthonormalInsertions A i) (g : OrthonormalInsertions B' j)

include h g in
/-- Exchanging the two inputs of fusion produces their exchange scalar. -/
theorem fusionOp_swap (C : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
    (o : O.HSProjector)
    (T : ∀ a, sectors.Resolution (Y a)) {e : ℂ}
    (hx : ∀ a b, (A a).Exchanges i (B' b) j e) (a : α) (b : β)
    (f : K ⟶ symmetricLaws.prod I J) (v : diagrams.kernelSpan cylinders (symmetricLaws.integralSectorDimensions
      sectors) T O) :
    (B' b).fusionOp (A a) C j i k o T (f ≫ (symmetricLaws.swapIso i j).hom) v =
      e • (A a).fusionOp (B' b) C i j k o T f v := by
  rw [TensorInsertion.fusionOp_apply, TensorInsertion.fusionOp_apply,
    ← symmetricLaws.fusionRoute_swap, refOp_comp, LinearMap.comp_apply]
  exact h.take_cross_take g o T hx a b _

end OrthonormalInsertions
end Wormholes.TracePairingData.MorphismDiagrams
