module

public import Wormholes.TransposeLaws

/-!
# Partial duality on the Hilbert spaces of morphisms

The identity for composition and partial duality of bordisms extends to
the four Hilbert spaces of morphisms by continuity. An endomorphism
of C on the output side acts by its transpose on the input C̄.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) {partitionFunction : PartitionFunction reflection}
    (traceFolds : bordisms.TraceFolds)
  {A B C X Y : Obj}

/-- The unitary identifying morphisms X → A ⊔ C with morphisms X ⊔ C̄ → A. -/
def dualizeRightOutputUnitary (partitionFunction : PartitionFunction reflection) (X A C : Obj) :
    bordisms.HSHom partitionFunction X (disjointUnion.obj A C) ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction
      (disjointUnion.obj X (kets.bar C)) A :=
  symmetricLaws.ketBoundaryIsos.partialComposition.rightOutputUnitary partitionFunction X A C

@[simp]
theorem dualizeRightOutputUnitary_ket (b : bordisms.Hom X (disjointUnion.obj A C)) :
    symmetricLaws.dualizeRightOutputUnitary partitionFunction X A C (bordisms.ket partitionFunction b) =
      bordisms.ket partitionFunction (symmetricLaws.ketBoundaryIsos.dualizeRightOutput X A C b) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.rightOutputUnitary_ket partitionFunction b

/-- Partial duality takes postcomposition on C to precomposition on C̄. -/
theorem dualizeRightOutput_comp (f : bordisms.HSHom partitionFunction A B)
    (g : bordisms.HSHom partitionFunction C C)
    (a : bordisms.HSHom partitionFunction Y X) (b : bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) :
    symmetricLaws.dualizeRightOutputUnitary partitionFunction Y B C
      (compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _
        (disjointUnion.tensor partitionFunction _ _ _ _ f g) b) a) =
      compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ f
        (symmetricLaws.dualizeRightOutputUnitary partitionFunction X A C b))
        (disjointUnion.tensor partitionFunction _ _ _ _ a (symmetricLaws.ketBoundaryIsos.transposeEnd
          partitionFunction C g)) := by
  rw [symmetricLaws.ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds symmetricLaws.glue]
  induction g using (bordisms.homKernel partitionFunction C C).induction_ket with
  | hclosed =>
    unfold KetBoundaryIsos.daggerConjugateEnd
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp [KetBoundaryIsos.daggerConjugateEnd]
  | hadd x y hx hy =>
    simp only [KetBoundaryIsos.daggerConjugateEnd, map_add, add_apply] at *
    rw [hx, hy]
  | hsmul c x hx =>
    simp only [KetBoundaryIsos.daggerConjugateEnd, map_smulₛₗ, RingHom.id_apply, smul_apply,
      starRingEnd_apply, star_star] at *
    rw [hx]
  | hket g =>
    induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul c x hx => simp only [map_smul, smul_apply, hx]
    | hket f =>
      induction a using (bordisms.homKernel partitionFunction Y X).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
      | hsmul c x hx => simp only [map_smul, smul_apply, hx]
      | hket a =>
        induction b using (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
        | hsmul c x hx => simp only [map_smul, smul_apply, hx]
        | hket b =>
          rw [symmetricLaws.ketBoundaryIsos.daggerConjugateEnd_ket partitionFunction symmetricLaws.glue,
            disjointUnion.tensor_ket, compose_ket, compose_ket,
            symmetricLaws.dualizeRightOutputUnitary_ket, symmetricLaws.dualizeRightOutputUnitary_ket,
              disjointUnion.tensor_ket,
            compose_ket, compose_ket]
          exact congrArg (bordisms.ket partitionFunction) (symmetricLaws.coherent.dualizeRightOutput_comp f
            g a b)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
