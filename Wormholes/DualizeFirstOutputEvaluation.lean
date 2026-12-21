module

public import Wormholes.PartialDualityMatrices
public import Wormholes.LinkEvaluation

/-!
# Matrix coefficients after Frobenius reciprocity

For each pair of indices, use the identification of morphisms
Xⱼ → V ⊔ Xᵢ with morphisms Xⱼ ⊔ V̄ → Xᵢ. For matrix coefficients
on product vectors, conjugate the coordinates in the dual factor.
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
  (matrixDiagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector)
    (B : Type u) [Fintype B]

namespace Leading

variable {matrixDiagrams symmetricLaws v B} (A : matrixDiagrams.Leading symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

abbrev diagrams := (A.link hv).diagrams cylinders (symmetricLaws.integralSectorDimensions sectors) T T'

theorem transfer_dualizeFirstOutput (i j) (f : X j ⟶ symmetricLaws.prod V (X i)) (m : Matrix (B × E i) (E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (x j) (A.hom i j) f m) :
    (A.diagrams hv sectors T T').transfer (.inl i) (.inr j)
      ((T' j).decomposition.operator cylinders (T i).decomposition (symmetricLaws.dualizeFirstOutput (x i) v
        (x j) f)) =
        matrixDualizeFirstOutput (E j) (E i) B m :=
  (A.link hv).transfer_of_evaluates cylinders (symmetricLaws.integralSectorDimensions sectors) T T' i j _ _
    (A.dualizeFirstOutput_evaluates hv i j f m he)

theorem transfer_vector (i j) (f : X j ⟶ symmetricLaws.prod V (X i)) (m : Matrix (B × E i) (E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (x j) (A.hom i j) f m)
    (a : E i → ℂ) (b : E j → ℂ) (w : B → ℂ) :
    star (productVector w a) ⬝ᵥ m.mulVec b =
    star a ⬝ᵥ ((A.diagrams hv sectors T T').transfer (.inl i) (.inr j)
      ((T' j).decomposition.operator cylinders (T i).decomposition (symmetricLaws.dualizeFirstOutput (x i) v
        (x j) f))).mulVec
        (productVector b (star w)) := by
  rw [A.transfer_dualizeFirstOutput hv sectors T T' i j f m he]
  exact matrixDualizeFirstOutput_vector m a b w

theorem transfer_old (i j) (f : X j ⟶ X i) :
    (A.diagrams hv sectors T T').transfer (.inl i) (.inl j)
      ((T j).decomposition.operator cylinders (T i).decomposition f) =
      matrixDiagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T i j f :=
  (A.link hv).transfer_original cylinders (symmetricLaws.integralSectorDimensions sectors) T T' i j _

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
