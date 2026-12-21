module

public import Wormholes.BUBarRelabel

/-!
# Conjugation and disjoint union of overlap states

The geometric tensor comparison acts on both boundaries of an overlap.
The label identity extends separately in the two variables, with conjugate
scalar multiplication on both sides.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Disjoint union intertwines overlap conjugation after relabeling
the two endpoints by the geometric tensor comparison. -/
theorem hsConjugation_tensor
    (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
    (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
      boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
        (symmetricLaws.glue.conj g))) =
        symmetricLaws.glue.conj (disjointUnion.pair f g))
    {A B C V : Obj} (x : bordisms.HSHom partitionFunction A B) (y : bordisms.HSHom partitionFunction C V) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ (μ B V)
      (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (μ A C) _
        (disjointUnion.tensor partitionFunction _ _ _ _ (hsConjugation symmetricLaws unitorLaws
          partitionFunction traceFolds A B x)
          (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds C V y))) =
      hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds _ _ (disjointUnion.tensor
        partitionFunction _ _ _ _ x y) := by
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x x' hx hx' => simp only [map_add, add_apply, hx, hx']
  | hsmul c x hx => simp only [map_smul, map_smulₛₗ, smul_apply, hx]
  | hket f =>
    induction y using (bordisms.homKernel partitionFunction C V).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul c y hy => simp only [map_smul, map_smulₛₗ, hy]
    | hket g =>
      rw [hsConjugation_ket, hsConjugation_ket, disjointUnion.tensor_ket,
        preUnitary_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket, disjointUnion.tensor_ket,
        hsConjugation_ket, hμ]

end Wormholes.TracePairingData.CBU
