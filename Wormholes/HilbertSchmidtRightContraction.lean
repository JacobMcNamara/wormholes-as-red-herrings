module

public import Wormholes.KetAndTranspose

/-!
# Contraction on the right in 𝒞_BU^HS

Use (3.31) to form the ket of a Hilbert–Schmidt endomorphism of A
and tensor it on the right of the composite of two endomorphisms
of Ā. This gives a morphism Ā → Ā ⊔ (A ⊔ Ā). The contraction
identity on bordisms extends by continuity and density in each
of its six arguments.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)

/-- The morphism Ā → Ā ⊔ (A ⊔ Ā) given by (b ∘ c) ⊔ |f⟩. -/
def insertRightHS (A : Obj) (f : bordisms.HSHom partitionFunction A A)
    (b c : bordisms.HSHom partitionFunction (kets.bar A) (kets.bar A)) :
    bordisms.HSHom partitionFunction (kets.bar A) (disjointUnion.obj (kets.bar A)
      (disjointUnion.obj A (kets.bar A))) :=
  compose partitionFunction traceFolds (kets.bar A) (disjointUnion.obj (kets.bar A) spatial.empty)
    (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A)))
    (disjointUnion.tensor partitionFunction (kets.bar A) (kets.bar A) spatial.empty (disjointUnion.obj A
      (kets.bar A))
      b (kets.ketHomUnitary partitionFunction A A f))
    (ketBoundaryIsos.postUnitary partitionFunction (kets.bar A) (boundaryOps.unitR (kets.bar A)) c)

@[simp]
theorem insertRightHS_ket (A : Obj) (f : bordisms.Hom A A)
    (b c : bordisms.Hom (kets.bar A) (kets.bar A)) :
    ketBoundaryIsos.insertRightHS partitionFunction traceFolds A (bordisms.ket partitionFunction f)
      (bordisms.ket partitionFunction b) (bordisms.ket partitionFunction c) =
      bordisms.ket partitionFunction (boundaryOps.insertRight A f b c) := by
  simp only [insertRightHS, kets.ketHomUnitary_ket, disjointUnion.tensor_ket,
    ketBoundaryIsos.postUnitary_ket, compose_ket, BoundaryOps.insertRight]

theorem transposeEnd_dagger_ket (gluing : boundaryOps.Gluing) (A : Obj) (f : bordisms.Hom A A) :
    ketBoundaryIsos.transposeEnd partitionFunction A (bordisms.dagger partitionFunction (bordisms.ket
      partitionFunction f)) = bordisms.ket partitionFunction (gluing.conj f) := by
  rw [bordisms.dagger_ket, ketBoundaryIsos.transposeEnd_ket partitionFunction gluing, bordisms.invol]

/-- The right contraction identity for Hilbert–Schmidt morphisms. -/
theorem contractRightHS (gluing : boundaryOps.Gluing) (A : Obj)
    (f g : bordisms.HSHom partitionFunction A A) (b c d e : bordisms.HSHom partitionFunction (kets.bar A)
      (kets.bar A)) :
    compose partitionFunction traceFolds (kets.bar A) (disjointUnion.obj (kets.bar A)
      (disjointUnion.obj A (kets.bar A))) (kets.bar A)
      (bordisms.dagger partitionFunction (ketBoundaryIsos.insertRightHS partitionFunction traceFolds A f b c))
      (ketBoundaryIsos.postUnitary partitionFunction (kets.bar A) (boundaryOps.exchangeOuterRight A (kets.bar A))
        (ketBoundaryIsos.insertRightHS partitionFunction traceFolds A g d e)) =
      compose partitionFunction traceFolds (kets.bar A) (kets.bar A) (kets.bar A)
        (bordisms.dagger partitionFunction (compose partitionFunction traceFolds (kets.bar A) (kets.bar A)
          (kets.bar A) b c))
        (compose partitionFunction traceFolds (kets.bar A) (kets.bar A) (kets.bar A)
          (ketBoundaryIsos.transposeEnd partitionFunction A
            (bordisms.dagger partitionFunction (compose partitionFunction traceFolds A A A (bordisms.dagger
              partitionFunction g) f)))
          (compose partitionFunction traceFolds (kets.bar A) (kets.bar A) (kets.bar A) d e)) := by
  unfold insertRightHS
  induction f using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul z x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction A A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul z x hx =>
      simp only [map_smul, smul_apply, map_smulₛₗ, starRingEnd_apply, star_star, hx]
    | hket g =>
      induction b using (bordisms.homKernel partitionFunction (kets.bar A) (kets.bar A)).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
      | hsmul z x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
      | hket b =>
        induction c using (bordisms.homKernel partitionFunction (kets.bar A) (kets.bar A)).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
        | hsmul z x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
        | hket c =>
          induction d using (bordisms.homKernel partitionFunction (kets.bar A) (kets.bar A)).induction_ket with
          | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
          | hzero => simp
          | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
          | hsmul z x hx => simp only [map_smul, smul_apply, hx]
          | hket d =>
            induction e using (bordisms.homKernel partitionFunction (kets.bar A) (kets.bar A)).induction_ket with
            | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
            | hzero => simp
            | hadd x y hx hy => simp only [map_add, hx, hy]
            | hsmul z x hx => simp only [map_smul, hx]
            | hket e =>
              simp only [kets.ketHomUnitary_ket, disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket,
                compose_ket, bordisms.dagger_ket, ketBoundaryIsos.transposeEnd_ket partitionFunction gluing,
                  bordisms.invol]
              exact congrArg (bordisms.ket partitionFunction) (gluing.contractRight A f g b c d e)

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
