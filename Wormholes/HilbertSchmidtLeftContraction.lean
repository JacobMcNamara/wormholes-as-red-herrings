module

public import Wormholes.KetAndTranspose

/-!
# Contraction on the left in 𝒞_BU^HS

Use (3.31) to form the ket of a Hilbert–Schmidt endomorphism of A
and tensor it on the left of the composite of two endomorphisms
of A. This gives a morphism A → (A ⊔ Ā) ⊔ A. The contraction
identity on bordisms extends by continuity and density in each
of its six arguments.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)

/-- The morphism A → (A ⊔ Ā) ⊔ A given by |f⟩ ⊔ (b ∘ c). -/
def insertLeftHS (A : Obj) (f b c : bordisms.HSHom partitionFunction A A) :
    bordisms.HSHom partitionFunction A (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) :=
  compose partitionFunction traceFolds A (disjointUnion.obj spatial.empty A)
    (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A)
    (disjointUnion.tensor partitionFunction spatial.empty (disjointUnion.obj A (kets.bar A)) A A
      (kets.ketHomUnitary partitionFunction A A f) b)
    (ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.unitL A) c)

@[simp]
theorem insertLeftHS_ket (A : Obj) (f b c : bordisms.Hom A A) :
    ketBoundaryIsos.insertLeftHS partitionFunction traceFolds A (bordisms.ket partitionFunction f)
      (bordisms.ket partitionFunction b) (bordisms.ket partitionFunction c) =
      bordisms.ket partitionFunction (boundaryOps.insertLeft A f b c) := by
  simp only [insertLeftHS, kets.ketHomUnitary_ket, disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket,
    compose_ket, BoundaryOps.insertLeft]

/-- The left contraction identity for Hilbert–Schmidt morphisms. -/
theorem contractLeftHS (gluing : boundaryOps.Gluing) (A : Obj)
    (f g b c d e : bordisms.HSHom partitionFunction A A) :
    compose partitionFunction traceFolds A (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) A
      (bordisms.dagger partitionFunction (ketBoundaryIsos.insertLeftHS partitionFunction traceFolds A f b c))
      (ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.exchangeOuterLeft A (kets.bar A))
        (ketBoundaryIsos.insertLeftHS partitionFunction traceFolds A g d e)) =
      compose partitionFunction traceFolds A A A (bordisms.dagger partitionFunction (compose partitionFunction
        traceFolds A A A b c))
        (compose partitionFunction traceFolds A A A (compose partitionFunction traceFolds A A A g
          (bordisms.dagger partitionFunction f))
          (compose partitionFunction traceFolds A A A d e)) := by
  unfold insertLeftHS
  induction f using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction A A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul a x hx => simp only [map_smul, smul_apply, hx]
    | hket g =>
      induction b using (bordisms.homKernel partitionFunction A A).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
      | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
      | hket b =>
        induction c using (bordisms.homKernel partitionFunction A A).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
        | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
        | hket c =>
          induction d using (bordisms.homKernel partitionFunction A A).induction_ket with
          | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
          | hzero => simp
          | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
          | hsmul a x hx => simp only [map_smul, smul_apply, hx]
          | hket d =>
            induction e using (bordisms.homKernel partitionFunction A A).induction_ket with
            | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
            | hzero => simp
            | hadd x y hx hy => simp only [map_add, hx, hy]
            | hsmul a x hx => simp only [map_smul, hx]
            | hket e =>
              simp only [kets.ketHomUnitary_ket, disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket,
                compose_ket, bordisms.dagger_ket]
              exact congrArg (bordisms.ket partitionFunction) (gluing.contractLeft A f g b c d e)

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
