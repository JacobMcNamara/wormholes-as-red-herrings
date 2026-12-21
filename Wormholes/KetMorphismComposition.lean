module

public import Wormholes.KetAndTranspose

/-!
# Precomposition in the ket identification (3.31)

To compute the ket of g ∘ b ∘ f, apply g ⊔ (f̄)† to the ket
of b. We first define the action on the Ā component using
the adjoint and transposition. Extend the formula on bordisms
to Hilbert–Schmidt morphisms in all three variables.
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

namespace BoundaryOps.KetBoundaryIsos

variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds) (gluing : boundaryOps.Gluing)

/-- The map on endomorphisms of A extending N ↦ (N̄)†, expressed as the adjoint of the transpose of f†. -/
def daggerConjugateEnd (A : Obj) (f : bordisms.HSHom partitionFunction A A) : bordisms.HSHom partitionFunction
    (kets.bar A) (kets.bar A) :=
  bordisms.dagger partitionFunction (ketBoundaryIsos.transposeEnd partitionFunction A (bordisms.dagger
    partitionFunction f))

theorem daggerConjugateEnd_surjective (A : Obj) : Function.Surjective (ketBoundaryIsos.daggerConjugateEnd
    partitionFunction A) := by
  intro y
  refine ⟨bordisms.dagger partitionFunction ((ketBoundaryIsos.transposeEnd partitionFunction A).symm
    (bordisms.dagger partitionFunction y)), ?_⟩
  simp [daggerConjugateEnd]

include gluing

theorem daggerConjugateEnd_ket (f : bordisms.Hom A A) :
    ketBoundaryIsos.daggerConjugateEnd partitionFunction A (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (bordisms.dag (gluing.conj f)) := by
  rw [daggerConjugateEnd, bordisms.dagger_ket, ketBoundaryIsos.transposeEnd_ket partitionFunction gluing,
    bordisms.invol, bordisms.dagger_ket]

theorem ketHom_partial_comp (f : bordisms.HSHom partitionFunction A A)
    (g : bordisms.HSHom partitionFunction B C) (b : bordisms.HSHom partitionFunction A B) :
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g
      (ketBoundaryIsos.daggerConjugateEnd partitionFunction A f)) (kets.ketHomUnitary partitionFunction _ _ b) =
      kets.ketHomUnitary partitionFunction _ _ (compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ g b) f) := by
  induction f using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => unfold daggerConjugateEnd; exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp [daggerConjugateEnd]
  | hadd x y hx hy => simp only [daggerConjugateEnd, map_add, add_apply] at *; rw [hx, hy]
  | hsmul r x hx =>
    simp only [daggerConjugateEnd, map_smulₛₗ, RingHom.id_apply, smul_apply, starRingEnd_apply, star_star] at *
    rw [hx]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction B C).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul r x hx => simp only [map_smul, smul_apply, hx]
    | hket g =>
      induction b using (bordisms.homKernel partitionFunction A B).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
      | hsmul r x hx => simp only [map_smul, smul_apply, hx]
      | hket b =>
        rw [ketBoundaryIsos.daggerConjugateEnd_ket partitionFunction gluing, disjointUnion.tensor_ket,
          kets.ketHomUnitary_ket, compose_ket,
          compose_ket, compose_ket, kets.ketHomUnitary_ket, gluing.slide]

include ketBoundaryIsos in
/-- Endomorphisms of Ā are determined by the action of g ⊔ x on kets of endomorphisms of A, for all g. -/
theorem ket_second_ext {x y : bordisms.HSHom partitionFunction (kets.bar A) (kets.bar A)}
    (h : ∀ g b : bordisms.HSHom partitionFunction A A,
      compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g x)
        (kets.ketHomUnitary partitionFunction _ _ b) =
      compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g y)
        (kets.ketHomUnitary partitionFunction _ _ b)) :
    x = y := by
  obtain ⟨f,rfl⟩ := ketBoundaryIsos.daggerConjugateEnd_surjective partitionFunction A x
  obtain ⟨f',rfl⟩ := ketBoundaryIsos.daggerConjugateEnd_surjective partitionFunction A y
  apply congrArg (ketBoundaryIsos.daggerConjugateEnd partitionFunction A)
  apply right_faithful partitionFunction traceFolds cylinders
  ext b
  apply right_faithful partitionFunction traceFolds cylinders
  ext g
  have he := h g b
  rw [ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing,
    ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing, compose_assoc, compose_assoc] at he
  exact (kets.ketHomUnitary partitionFunction _ _).injective he

end BoundaryOps.KetBoundaryIsos
end Wormholes.TracePairingData
