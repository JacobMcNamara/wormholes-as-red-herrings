module

public import Wormholes.Prefix

/-!
# Equality of the two positive kernels under moving one output

This holds for arbitrary source maps and for independent choices
of resolution on the positive and dual sides.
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

namespace Prefix

variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))
  (Tpos : ∀ p, sectors.Resolution (sumObj X (fun i => symmetricLaws.prod V (X i)) p))

theorem kernel_move (i j) {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
    (resolution₀ : sectors.Resolution O) (resolution' : sectors.Resolution (symmetricLaws.prod O
      (symmetricLaws.dualObj v)))
    (f : O ⟶ symmetricLaws.prod V (X i)) (g : O ⟶ X j)
    (a : E i → ℂ) (b : E j → ℂ) (w : B → ℂ) :
    (A.system.matrix cylinders (symmetricLaws.integralSectorDimensions sectors) Tpos).kernel (K :=
      resolution₀.decomposition.Ix cylinders)
      ⟨.inr i, resolution₀.decomposition.operator cylinders (Tpos (.inr i)).decomposition f, productVector w a⟩
      ⟨.inl j, resolution₀.decomposition.operator cylinders (Tpos (.inl j)).decomposition g, b⟩ =
    (A.leading.diagrams hv sectors T T').kernel (K := resolution'.decomposition.Ix cylinders)
      ⟨.inl i, resolution'.decomposition.operator cylinders (T i).decomposition
        (symmetricLaws.dualizeFirstOutput (x i) v o f), a⟩
      ⟨.inr j, resolution'.decomposition.operator cylinders (T' j).decomposition (symmetricLaws.tensorMap g
        (𝟙 (symmetricLaws.dualObj v))),
        productVector b (star w)⟩ := by
  refine (A.system.kernel_eq_eval cylinders (symmetricLaws.integralSectorDimensions sectors) Tpos resolution₀
    (.inr i) (.inl j) f g (productVector w a) b).trans ?_
  exact A.leading.kernel_dualizeFirstOutput hv sectors T T' i j o resolution' f g _
    (A.system.evaluates cylinders (symmetricLaws.integralSectorDimensions sectors) Tpos (.inr i) (.inl j)
      (imageDagger partitionFunction traceFolds g ≫ f)) a b w

end Prefix
end MorphismDiagrams
end Wormholes.TracePairingData
