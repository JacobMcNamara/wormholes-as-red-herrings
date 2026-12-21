module

public import Wormholes.BlockDiagrams
public import Wormholes.MorphismEvaluation

/-!
# Evaluation on arbitrary mixed maps via positive maps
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
  {boundaryOps : BoundaryOps kets} {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (symmetricLaws : boundaryOps.SymmetricLaws) {V : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {v : ∀ a, (V a).HSProjector} {B : κ → Type u} [∀ a, Fintype (B a)]

namespace BlockFront

variable {symmetricLaws} {M : BlockRows x E symmetricLaws v B} {s : κ → κ → ℂ}
  (A : BlockFront symmetricLaws v B M s)
  (h : BlockLaws symmetricLaws v s)


set_option maxHeartbeats 1400000 in
theorem mixedDiagrams_evaluates (a b : κ) (i j : ι)
    (f : symmetricLaws.prod (V b) (X j) ⟶ symmetricLaws.prod (V a) (X i))
    (m : Matrix (B a × E i) (B b × E j) ℂ)
    (he : MatrixMorphismPair.Evaluates (symmetricLaws.prodHSProjector (v b) (x j)) (M.hom (a,i) (b,j)) f m) :
    MatrixMorphismPair.Evaluates (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a)))
      ((A.mixedDiagrams h).hom (b,i) (a,j))
      (symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) f) (s a b • matrixPartialTransposeBetween
        (E j) (E i) (B a) (B b) m) := by
  obtain ⟨g,hg⟩ := he.1
  refine ⟨⟨_,⟨(m,g),hg,rfl⟩⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  change ((s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) p.1)ᴴ *
      (s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) m)).trace =
    inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a))).outKet
      (symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) p.2))
      ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a))).outKet
        (symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) f))
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h.real, h.mul_self, one_smul, matrixPartialTransposeBetween_pairing,
      symmetricLaws.partialTransposeBetween_inner]
  exact he.2 p hp

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ d : κ × ι, sectors.Resolution (symmetricLaws.prod (V d.1) (X d.2)))
  (T' : ∀ d : κ × ι, sectors.Resolution (symmetricLaws.prod (X d.2) (symmetricLaws.dualObj (v d.1))))

theorem mixedDiagrams_eval (a b : κ) (i j : ι)
    (f : symmetricLaws.prod (V b) (X j) ⟶ symmetricLaws.prod (V a) (X i)) :
    (A.mixedDiagrams h).eval cylinders hi T' (b,i) (a,j) (symmetricLaws.partialTransposeBetween (x j) (x i)
      (v a) (v b) f) =
      s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) (M.eval cylinders hi T (a,i) (b,j) f) :=
  ((A.mixedDiagrams h).evaluates cylinders hi T' (b,i) (a,j) _).unique
    (A.mixedDiagrams_evaluates h a b i j f _ (M.evaluates cylinders hi T (a,i) (b,j) f))

theorem mixedDiagrams_eval_any (a b : κ) (i j : ι)
    (g : symmetricLaws.prod (X j) (symmetricLaws.dualObj (v a)) ⟶ symmetricLaws.prod (X i)
      (symmetricLaws.dualObj (v b))) :
    (A.mixedDiagrams h).eval cylinders hi T' (b,i) (a,j) g =
      s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b)
        (M.eval cylinders hi T (a,i) (b,j) (symmetricLaws.undoPartialTransposeBetween (x j) (x i) (v a)
          (v b) g)) := by
  have he := A.mixedDiagrams_eval h hi T T' a b i j (symmetricLaws.undoPartialTransposeBetween (x j) (x i)
    (v a) (v b) g)
  rwa [symmetricLaws.partialTransposeBetween_undoPartialTransposeBetween] at he

end BlockFront
end MorphismDiagrams
end Wormholes.TracePairingData
