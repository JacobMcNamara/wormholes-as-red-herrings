module

public import Wormholes.GramMatrixPartialDuality

/-!
# Frobenius reciprocity for group actions on tensor products

An action on Y ⊔ V gives a family of morphisms
(Y ⊔ V) ⊔ V̄ → Y. Applying the same identification to the
matrices preserves equality of Gram matrices. In particular,
we can compare the two spans of permutations of tensor factors.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

open Matrix

variable {B I J K : Type*} [Group B] [Fintype I] [Fintype J] [Fintype K]
  {M : MatrixAction B I} (a : (symmetricLaws.prod Y V).TracedAction M) (e : J × K ≃ I)

def dualizedAction (g : B) :
    MatrixMorphismPair (symmetricLaws.prod (symmetricLaws.prod Y V) (symmetricLaws.dualObj v)) Y (I × K) J :=
  (matrixDualizeRightOutput I J K ((M.mat g).submatrix e id),
    symmetricLaws.dualizeRightOutputEquiv a.hsProjector y v (a.act g))

theorem dualizedAction_match :
    GramMatch (symmetricLaws.prodHSProjector a.hsProjector (symmetricLaws.dualHSProjector v))
      (Set.range (symmetricLaws.dualizedAction y v a e)) := by
  have h := (symmetricLaws.dualizePair_match_iff a.hsProjector y v _).mpr ((a.gramMatch cylinders).reindexRows e)
  rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
  exact h _ ⟨_, ⟨_, ⟨g,rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨k,rfl⟩, rfl⟩, rfl⟩

theorem dualizedAction_pairing (g k : B) :
    ((symmetricLaws.dualizedAction y v a e g).1ᴴ * (symmetricLaws.dualizedAction y v a e k).1).trace =
      (M.mat (g⁻¹ * k)).trace := by
  simp only [dualizedAction, matrixDualizeRightOutput_pairing, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, M.mul, M.dagger]

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (twistLaws :
  boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

/-- A permutation of the factors of X^(n+1) gives a map X^(n+1) ⊔ overline(X^n) → X by duality. -/
def dualizedTensorPower (σ : Equiv.Perm (Fin (n+1))) :
    MatrixMorphismPair (symmetricLaws.prod (symmetricLaws.powerObj sectors i (n+1)) (symmetricLaws.dualObj
      (symmetricLaws.powerHSProjector sectors i n)))
      (sectors.rep i) ((Fin (n+1) → Fin (sectors.d cylinders i)) × (Fin n → Fin (sectors.d cylinders i)))
      (Fin (sectors.d cylinders i)) :=
  symmetricLaws.dualizedAction ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))) σ

theorem dualizedTensorPower_match :
    GramMatch (symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i (n+1))
      (symmetricLaws.dualHSProjector (symmetricLaws.powerHSProjector sectors i n)))
      (Set.range (symmetricLaws.dualizedTensorPower sectors twistLaws i n)) :=
  symmetricLaws.dualizedAction_match ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i)))

theorem dualizedTensorPower_faithful (p) (hp : p ∈ Submodule.span ℂ (Set.range
    (symmetricLaws.dualizedTensorPower sectors twistLaws i n))) :
    p.1 = 0 ↔ p.2 = 0 :=
  (symmetricLaws.dualizedTensorPower_match sectors twistLaws i n).span.faithful p hp

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
