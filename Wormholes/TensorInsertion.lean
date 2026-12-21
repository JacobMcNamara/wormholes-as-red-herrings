module

public import Wormholes.TensorSpace
public import Wormholes.SectorDimension

/-!
# Inserting one tensor factor in the proof of (9.11)

Take a morphism r : K ⊔ J → O. For each index a, insertion
takes f : J → Yₐ to a morphism O → Y_{a′} and acts on the
corresponding vector. The reverse operation acts on g : O → Y_b
and its vector. In the example of tensor powers a′ has one more
factor K, and the reverse operation adds a dual factor at b.

`matrixElement` expresses the same matrix element on the two
sides of this duality. `eval_insertDual` is the corresponding identity
for the evaluation of morphisms. Together they prove adjointness
for the positive kernel in `adjointPair`. See `powerInsertion` for
the construction from a sector μ and a vector in ℂ^{d_μ}.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)
  (K : ProjectorImage bordisms partitionFunction traceFolds) (diagrams : MorphismDiagrams Y B y)

/-- Insertion and its adjoint, with the identities used to move
a tensor factor from one side of a matrix element to the other. -/
structure TensorInsertion where
  withFactor : κ → κ
  withDual : κ → κ
  insertHom : ∀ {J O : ProjectorImage bordisms partitionFunction traceFolds}, J.HSProjector → O.HSProjector →
    (symmetricLaws.prod K J ⟶ O) → ∀ a, (J ⟶ Y a) → (O ⟶ Y (withFactor a))
  insertDualHom : ∀ {J O : ProjectorImage bordisms partitionFunction traceFolds}, J.HSProjector → O.HSProjector →
    (symmetricLaws.prod K J ⟶ O) → ∀ a, (O ⟶ Y a) → (J ⟶ Y (withDual a))
  insertVector : ∀ a, (B a → ℂ) → (B (withFactor a) → ℂ)
  insertDualVector : ∀ a, (B a → ℂ) → (B (withDual a) → ℂ)
  move : ∀ a b, Matrix (B (withFactor a)) (B b) ℂ →ₗ[ℂ] Matrix (B a) (B (withDual b)) ℂ
  mem : ∀ a b M, M ∈ diagrams.matrixSpace (withFactor a) b → move a b M ∈ diagrams.matrixSpace a (withDual b)
  matrixElement : ∀ a b M p q,
    star (insertVector a p) ⬝ᵥ Matrix.mulVec M q =
      star p ⬝ᵥ (move a b M).mulVec (insertDualVector b q)
  natural : ∀ {J O J' O' : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (o : O.HSProjector) (j' : J'.HSProjector) (o' : O'.HSProjector)
    (r : symmetricLaws.prod K J ⟶ O) (r' : symmetricLaws.prod K J' ⟶ O') (c : J' ⟶ J) (d : O' ⟶ O),
    symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds c) ≫ r' = r ≫
      imageDagger partitionFunction traceFolds d →
    ∀ a (f : J ⟶ Y a), insertHom j' o' r' a (c ≫ f) = d ≫ insertHom j o r a f
  eval_insertDual : ∀ (T : ∀ a, sectors.Resolution (Y a)) {J O : ProjectorImage bordisms partitionFunction
    traceFolds}
    (j : J.HSProjector) (o : O.HSProjector) (r : symmetricLaws.prod K J ⟶ O)
    (a b) (f : J ⟶ Y a) (g : O ⟶ Y b),
    move a b (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T (withFactor a) b
      (imageDagger partitionFunction traceFolds g ≫ insertHom j o r a f)) =
    diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a (withDual b)
      (imageDagger partitionFunction traceFolds (insertDualHom j o r b g) ≫ f)


end MorphismDiagrams
end Wormholes.TracePairingData
