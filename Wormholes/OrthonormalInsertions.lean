module

public import Wormholes.ReferencePair

/-!
# Orthogonality and completeness for insertion of a basis

For the basis vectors eₐ of ℂ^{d_μ}, let Iₐ be insertion on
the span of the kernel columns. We express Iₐ† I_b = δₐb 1
and ∑ₐ Iₐ Iₐ† = 1 by pairing with those columns. These two
identities are used to prove unitarity of (9.11).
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
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  {ι₀ : Type*} [Fintype ι₀] (A : ι₀ → TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)

/-- In the pairing, `columns` says I_c† I_d = δ_{cd} 1 for insertions
of basis vectors and `rows` gives the completeness relation ∑_c I_c I_c† = 1. -/
structure OrthonormalInsertions : Prop where
  columns : ∀ (T : ∀ a, sectors.Resolution (Y a)) {J : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector)
    (c d : ι₀) (p q : diagrams.KernelIndex J),
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p)
        (((A d).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward q) =
      if c = d then diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q else 0
  rows : ∀ (T : ∀ a, sectors.Resolution (Y a)) {J : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector)
    (p q : diagrams.KernelIndex (symmetricLaws.prod K J)),
    (∑ c : ι₀, diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward p)
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward q)) =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q


end MorphismDiagrams
end Wormholes.TracePairingData
