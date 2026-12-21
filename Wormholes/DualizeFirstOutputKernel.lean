module

public import Wormholes.DualizeFirstOutputEvaluation
public import Wormholes.DiagramKernel

/-!
# Frobenius reciprocity in the kernel of matrix coefficients

For two morphisms with a common source, passing the first output
V of one to the dual input corresponds to tensoring the other with
the identity of V̄. This works for any common source.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

open Matrix


universe u


open scoped Kronecker

namespace MorphismDiagrams

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (diagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector)
    (B : Type u) [Fintype B]

theorem kernel_eq_eval (cylinders : bordisms.CylinderSemigroup) {sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds} (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ i, sectors.Resolution (X i)) {O : ProjectorImage bordisms partitionFunction traceFolds}
      (resolution : sectors.Resolution O)
    (i j) (f : O ⟶ X i) (g : O ⟶ X j) (a : E i → ℂ) (b : E j → ℂ) :
    (diagrams.matrix cylinders hi T).kernel (K := resolution.decomposition.Ix cylinders)
      ⟨i, resolution.decomposition.operator cylinders (T i).decomposition f, a⟩
      ⟨j, resolution.decomposition.operator cylinders (T j).decomposition g, b⟩ =
    star a ⬝ᵥ (diagrams.eval cylinders hi T i j (imageDagger partitionFunction traceFolds g ≫ f)).mulVec b := by
  simp only [MatrixDiagrams.kernel, eval, LinearMap.comp_apply]
  rw [(T j).decomposition.operator_comp cylinders resolution.decomposition (T i).decomposition,
    resolution.decomposition.operator_dagger cylinders (T j).decomposition]

namespace Leading

variable {diagrams symmetricLaws v B} (A : diagrams.Leading symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem kernel_dualizeFirstOutput (i j) {O : ProjectorImage bordisms partitionFunction traceFolds}
    (o : O.HSProjector)
    (resolution' : sectors.Resolution (symmetricLaws.prod O (symmetricLaws.dualObj v)))
    (f : O ⟶ symmetricLaws.prod V (X i)) (g : O ⟶ X j) (m : Matrix (B × E i) (E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (x j) (A.hom i j) (imageDagger partitionFunction traceFolds g ≫ f) m)
    (a : E i → ℂ) (b : E j → ℂ) (w : B → ℂ) :
    star (productVector w a) ⬝ᵥ m.mulVec b =
    (A.diagrams hv sectors T T').kernel (K := resolution'.decomposition.Ix cylinders)
      ⟨.inl i, resolution'.decomposition.operator cylinders (T i).decomposition
        (symmetricLaws.dualizeFirstOutput (x i) v o f), a⟩
      ⟨.inr j, resolution'.decomposition.operator cylinders (T' j).decomposition (symmetricLaws.tensorMap g
        (𝟙 (symmetricLaws.dualObj v))),
        productVector b (star w)⟩ := by
  have h : (T' j).decomposition.operator cylinders (T i).decomposition
        (symmetricLaws.dualizeFirstOutput (x i) v (x j) (imageDagger partitionFunction traceFolds g ≫ f)) =
      resolution'.decomposition.operator cylinders (T i).decomposition (symmetricLaws.dualizeFirstOutput
        (x i) v o f) *
        (resolution'.decomposition.operator cylinders (T' j).decomposition (symmetricLaws.tensorMap g (𝟙
          (symmetricLaws.dualObj v))))ᴴ := by
    rw [← (resolution'.decomposition.operator_dagger cylinders (T' j).decomposition),
      ← (T' j).decomposition.operator_comp cylinders resolution'.decomposition (T i).decomposition,
      ← symmetricLaws.dualizeFirstOutput_pre (x i) v o (x j)]
    simp only [BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.dagger_tensorHom,
      imageDagger_id]
  rw [A.transfer_vector hv sectors T T' i j _ m he a b w, h]
  rfl

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
