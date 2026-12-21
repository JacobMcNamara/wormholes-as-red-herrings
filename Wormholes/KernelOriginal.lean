module

public import Wormholes.DualizeFirstOutputKernel

/-!
# The original part of the kernel of a dual extension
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

namespace Leading

variable {diagrams symmetricLaws v B} (A : diagrams.Leading symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem kernel_old (i j) {O : ProjectorImage bordisms partitionFunction traceFolds} (resolution :
    sectors.Resolution O)
    (f : O ⟶ X i) (g : O ⟶ X j) (a : E i → ℂ) (b : E j → ℂ) :
    (A.diagrams hv sectors T T').kernel (K := resolution.decomposition.Ix cylinders)
      ⟨.inl i, resolution.decomposition.operator cylinders (T i).decomposition f, a⟩
      ⟨.inl j, resolution.decomposition.operator cylinders (T j).decomposition g, b⟩ =
    star a ⬝ᵥ (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T i j (imageDagger
      partitionFunction traceFolds g ≫ f)).mulVec b := by
  have h := A.transfer_old hv sectors T T' i j (imageDagger partitionFunction traceFolds g ≫ f)
  rw [(T j).decomposition.operator_comp cylinders resolution.decomposition (T i).decomposition,
    resolution.decomposition.operator_dagger cylinders (T j).decomposition] at h
  exact congrArg (fun m : Matrix (E i) (E j) ℂ => star a ⬝ᵥ m.mulVec b) h

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
