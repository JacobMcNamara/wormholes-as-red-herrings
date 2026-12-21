module

public import Wormholes.KetMorphismComposition

/-!
# Transposition on Hilbert–Schmidt endomorphisms

Use the composition formula for kets and faithfulness of the
action on the second component. This proves that transposition
commutes with the adjoint and reverses composition.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.KetBoundaryIsos

variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds) (gluing : boundaryOps.Gluing)

private theorem inner_sandwich (g f x y : bordisms.HSHom partitionFunction A A) :
    inner ℂ (compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _
      (bordisms.dagger partitionFunction g) x) f) y =
      inner ℂ x (compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ g y)
        (bordisms.dagger partitionFunction f)) := by
  change inner ℂ ((compose partitionFunction traceFolds A A A).flip f
    (compose partitionFunction traceFolds _ _ _ (bordisms.dagger partitionFunction g) x)) y = _
  rw [← ContinuousLinearMap.adjoint_inner_right, flip_compose_adjoint, ← compose_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.flip_apply, compose_assoc]

include gluing

include traceFolds in
theorem daggerConjugateEnd_dagger (f : bordisms.HSHom partitionFunction A A) :
    bordisms.dagger partitionFunction (ketBoundaryIsos.daggerConjugateEnd partitionFunction A f) =
      ketBoundaryIsos.daggerConjugateEnd partitionFunction A (bordisms.dagger partitionFunction f) := by
  apply ketBoundaryIsos.ket_second_ext partitionFunction traceFolds gluing
  intro g b
  apply ext_inner_left ℂ
  intro v
  obtain ⟨a,rfl⟩ := (kets.ketHomUnitary partitionFunction A A).surjective v
  rw [ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing (bordisms.dagger
    partitionFunction f), LinearIsometryEquiv.inner_map_map,
    ← ContinuousLinearMap.adjoint_inner_left, compose_adjoint, disjointUnion.tensor_dagger,
      bordisms.dagger_invol,
    ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing, LinearIsometryEquiv.inner_map_map,
      inner_sandwich]

theorem daggerConjugateEnd_compose (f g : bordisms.HSHom partitionFunction A A) :
    ketBoundaryIsos.daggerConjugateEnd partitionFunction A (compose partitionFunction traceFolds _ _ _ g f) =
      compose partitionFunction traceFolds _ _ _ (ketBoundaryIsos.daggerConjugateEnd partitionFunction A f)
        (ketBoundaryIsos.daggerConjugateEnd partitionFunction A g) := by
  apply ketBoundaryIsos.ket_second_ext partitionFunction traceFolds gluing
  intro h b
  induction h using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, smul_apply, hx]
  | hket h =>
    obtain ⟨s,_,k,rfl⟩ := cylinders.cut h
    have hh : (bordisms.homKernel partitionFunction A A).ket (bordisms.comp (cylinders.cyl A s) k) =
        compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (cylinders.cyl A s))
          (bordisms.ket partitionFunction k) := (compose_ket partitionFunction traceFolds _ _).symm
    rw [hh, ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing,
      disjointUnion.tensor_interchange, compose_assoc partitionFunction traceFolds (disjointUnion.tensor
      partitionFunction _ _ _ _ _ _),
      ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing,
        ketBoundaryIsos.ketHom_partial_comp partitionFunction traceFolds gluing]
    simp only [compose_assoc]

include traceFolds in
theorem transposeEnd_eq (f : bordisms.HSHom partitionFunction A A) :
    ketBoundaryIsos.transposeEnd partitionFunction A f = ketBoundaryIsos.daggerConjugateEnd partitionFunction
      A f := by
  have h := ketBoundaryIsos.daggerConjugateEnd_dagger partitionFunction traceFolds gluing (bordisms.dagger
    partitionFunction f)
  simpa only [daggerConjugateEnd, bordisms.dagger_invol] using h

include traceFolds in
theorem transposeEnd_dagger (f : bordisms.HSHom partitionFunction A A) :
    bordisms.dagger partitionFunction (ketBoundaryIsos.transposeEnd partitionFunction A f) =
      ketBoundaryIsos.transposeEnd partitionFunction A (bordisms.dagger partitionFunction f) := by
  rw [ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds gluing, ketBoundaryIsos.transposeEnd_eq
    partitionFunction traceFolds gluing, ketBoundaryIsos.daggerConjugateEnd_dagger partitionFunction traceFolds
    gluing]

theorem transposeEnd_compose (f g : bordisms.HSHom partitionFunction A A) :
    ketBoundaryIsos.transposeEnd partitionFunction A (compose partitionFunction traceFolds _ _ _ g f) =
      compose partitionFunction traceFolds _ _ _ (ketBoundaryIsos.transposeEnd partitionFunction A f)
        (ketBoundaryIsos.transposeEnd partitionFunction A g) := by
  simp only [ketBoundaryIsos.transposeEnd_eq partitionFunction traceFolds gluing,
    ketBoundaryIsos.daggerConjugateEnd_compose partitionFunction traceFolds gluing]

end BoundaryOps.KetBoundaryIsos
end Wormholes.TracePairingData
