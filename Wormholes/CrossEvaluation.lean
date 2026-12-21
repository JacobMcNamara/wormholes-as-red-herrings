module

public import Wormholes.CrossDiagrams
public import Wormholes.MorphismEvaluation

/-!
# Evaluating arbitrary maps with a common trailing dual

The matrix after partial transposition can be computed in the positive
system, with independent resolutions chosen on the two sides.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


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

namespace DoubleFront

variable {symmetricLaws v B} {M : Front x E symmetricLaws v B} {e : ℂ} (A : DoubleFront symmetricLaws v B M e)
  (h : CrossingLaws symmetricLaws v e)

theorem partialTransposeDiagrams_evaluates (i j : ι) (f : symmetricLaws.prod V (X j) ⟶ symmetricLaws.prod V
    (X i))
    (m : Matrix (B × E i) (B × E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (symmetricLaws.prodHSProjector v (x j)) (M.hom i j) f m) :
    MatrixMorphismPair.Evaluates (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v))
      ((A.partialTransposeDiagrams h).hom i j)
      (symmetricLaws.partialTranspose (x j) (x i) v f) (e • matrixPartialTranspose (E j) (E i) B m) := by
  obtain ⟨g,hg⟩ := he.1
  refine ⟨⟨_,⟨(m,g),hg,rfl⟩⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  change ((e • matrixPartialTranspose (E j) (E i) B p.1)ᴴ * (e • matrixPartialTranspose (E j) (E i) B m)).trace =
    inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
      (symmetricLaws.partialTranspose (x j) (x i) v p.2))
      ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet
        (symmetricLaws.partialTranspose (x j) (x i) v f))
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h.real, h.mul_self, one_smul, matrixPartialTranspose_pairing, symmetricLaws.partialTranspose_inner]
  exact he.2 p hp

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (symmetricLaws.prod V (X i)))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem partialTransposeDiagrams_eval (i j : ι) (f : symmetricLaws.prod V (X j) ⟶ symmetricLaws.prod V (X i)) :
    (A.partialTransposeDiagrams h).eval cylinders hi T' i j (symmetricLaws.partialTranspose (x j) (x i) v f) =
      e • matrixPartialTranspose (E j) (E i) B (M.eval cylinders hi T i j f) :=
  ((A.partialTransposeDiagrams h).evaluates cylinders hi T' i j _).unique
    (A.partialTransposeDiagrams_evaluates h i j f _ (M.evaluates cylinders hi T i j f))

theorem partialTransposeDiagrams_eval_any (i j : ι)
    (g : symmetricLaws.prod (X j) (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v)) :
    (A.partialTransposeDiagrams h).eval cylinders hi T' i j g =
      e • matrixPartialTranspose (E j) (E i) B (M.eval cylinders hi T i j (symmetricLaws.undoPartialTranspose
        (x j) (x i) v g)) := by
  have hr := A.partialTransposeDiagrams_eval h hi T T' i j (symmetricLaws.undoPartialTranspose (x j) (x i) v g)
  rwa [symmetricLaws.partialTranspose_undoPartialTranspose] at hr


end DoubleFront
end MorphismDiagrams
end Wormholes.TracePairingData
