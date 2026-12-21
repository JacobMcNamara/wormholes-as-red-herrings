module

public import Wormholes.TensorRepresentation

/-!
# Kets of positive cylinders and arbitrary bordisms

For N : A ⟶ B, (3.31) gives the ket bordism |N⟩_Bord with
boundary B ⊔ Ā. Equation (3.32) identifies the trace pairing
with its overlap. Partial composition (A.37) transfers a cylinder
to the conjugate boundary.

Given Hilbert spaces and evolution operators with a tensor product
identification, the matrix coefficient formula for cylinder states
suffices for all bordisms. Cut a cylinder off the incoming boundary,
divide it in half, and use adjoints and tensor naturality.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}

/-- The bijection (3.31), the trace pairing (3.32) and
partial composition (A.37) in the case of positive cylinders. -/
structure KetBordisms (spatial : bordisms.SpatialData) (disjointUnion : bordisms.TensorData) (cylinders :
    bordisms.CylinderSemigroup) where
  bar : Obj → Obj
  ketBordism : ∀ A B, bordisms.Hom A B ≃ bordisms.Hom spatial.empty (disjointUnion.obj B (bar A))
  tracePairing_ketBordism : ∀ {A B} (f g : bordisms.Hom A B),
    bordisms.tracePairing (ketBordism A B f) (ketBordism A B g) = bordisms.tracePairing f g
  slide : ∀ {A B} (f : bordisms.Hom A B) (s t : ℝ), 0 < s → 0 < t →
    bordisms.comp (disjointUnion.pair f (cylinders.cyl (bar A) t)) (ketBordism A A (cylinders.cyl A s)) =
      ketBordism A B (bordisms.comp f (cylinders.cyl A (s + t)))

namespace KetBordisms

universe h

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (V : EuclideanEvolution.Factorization evolution disjointUnion)
  (J : ∀ A, evolution.stateSpace A ≃ₗᵢ⋆[ℂ] evolution.stateSpace (kets.bar A))
  (hJ : ∀ A t, 0 < t → ∀ x,
    evolution.op (cylinders.cyl (kets.bar A) t) (J A x) = J A (evolution.op (cylinders.cyl A t) x))
  (hcoeff : ∀ A s, 0 < s → ∀ (x y : evolution.stateSpace A),
    inner ℂ (V.pure A (kets.bar A) y (J A x))
      (evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one) =
        inner ℂ y (evolution.op (cylinders.cyl A s) x))
  {A B : Obj}

/-- By (3.32) and (7.6), the states prepared by |f⟩_Bord and |g⟩_Bord
have inner product ζ(tr_Bord(f† ∘ g)). -/
theorem inner_ketBordism (f g : bordisms.Hom A B) :
    inner ℂ (evolution.op (kets.ketBordism A B f) evolution.one) (evolution.op (kets.ketBordism A B g)
      evolution.one) =
      partitionFunction.ζ (bordisms.tracePairing f g) := by
  have H := evolution.prepare_gram (disjointUnion.obj B (kets.bar A))
    (spatial.prepare _ (kets.ketBordism A B f)) (spatial.prepare _ (kets.ketBordism A B g))
  simpa only [EuclideanEvolution.prepare, Equiv.symm_apply_apply, partitionFunction.kernel_value,
    spatial.pairing, kets.tracePairing_ketBordism] using H

include hJ hcoeff in
/-- Tensor naturality transfers the cylinder coefficient identity to an arrow
with a positive incoming collar. -/
theorem collared_matrix_coeff (f : bordisms.Hom A B) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    inner ℂ (V.pure B (kets.bar A) y (J A x))
      (evolution.op (kets.ketBordism A B (bordisms.comp f (cylinders.cyl A (s + t)))) evolution.one) =
        inner ℂ y (evolution.op (bordisms.comp f (cylinders.cyl A (s + t))) x) := by
  calc
    _ = inner ℂ (V.pure B (kets.bar A) y (J A x))
        (evolution.op (disjointUnion.pair f (cylinders.cyl (kets.bar A) t))
          (evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one)) := by
      rw [← kets.slide f s t hs ht, evolution.comp, ContinuousLinearMap.comp_apply]
    _ = inner ℂ ((evolution.op (disjointUnion.pair f (cylinders.cyl (kets.bar A) t))).adjoint
        (V.pure B (kets.bar A) y (J A x)))
        (evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℂ (V.pure A (kets.bar A) (evolution.op (bordisms.dag f) y)
        (J A (evolution.op (cylinders.cyl A t) x)))
        (evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one) := by
      rw [← evolution.adjoint, disjointUnion.dagger, cylinders.self (kets.bar A) t ht, V.naturality, hJ A t ht]
    _ = inner ℂ (evolution.op (bordisms.dag f) y) (evolution.op (cylinders.cyl A s)
      (evolution.op (cylinders.cyl A t) x)) :=
      hcoeff A s hs _ _
    _ = inner ℂ y (evolution.op (bordisms.comp f (cylinders.cyl A (s + t))) x) := by
      rw [evolution.adjoint, ContinuousLinearMap.adjoint_inner_left,
        cylinders.add A s t hs ht, evolution.comp, evolution.comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]

include hJ hcoeff in
/-- Cutting and bisecting the incoming collar proves the matrix coefficient
identity for the ket of every bordism. -/
theorem matrix_coeff (f : bordisms.Hom A B) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    inner ℂ y (evolution.op f x) =
      inner ℂ (V.pure B (kets.bar A) y (J A x)) (evolution.op (kets.ketBordism A B f) evolution.one) := by
  obtain ⟨s, hs, g, hg⟩ := cylinders.cut (bordisms.dag f)
  have hf : bordisms.comp (bordisms.dag g) (cylinders.cyl A s) = f := by
    have H := congrArg bordisms.dag hg
    simpa only [bordisms.reverse, cylinders.self A s hs, bordisms.invol] using H
  have hhalf : 0 < s / 2 := half_pos hs
  have hsum : s / 2 + s / 2 = s := by ring
  have H := kets.collared_matrix_coeff evolution V J hJ hcoeff (bordisms.dag g)
    (s / 2) (s / 2) hhalf hhalf x y
  rw [hsum, hf] at H
  exact H.symm

/-- The ket identification, tensor product, and identities for
the cylinder and 𝒯̂ imply the matrix coefficient formula for all f. -/
def homKetData (A B : Obj) : EuclideanEvolution.HomKetData evolution A B where
  Hbar := evolution.stateSpace (kets.bar A)
  ketSpace := evolution.stateSpace (disjointUnion.obj B (kets.bar A))
  pure := fun y z => V.pure B (kets.bar A) y z
  pure_inner := fun y z y' z' => V.pure_inner B (kets.bar A) y y' z z'
  pure_dense := V.pure_dense B (kets.bar A)
  conj := J A
  ket := fun f => evolution.op (kets.ketBordism A B f) evolution.one
  ket_inner := kets.inner_ketBordism evolution
  matrix_coeff := kets.matrix_coeff evolution V J hJ hcoeff

end KetBordisms
end Wormholes.TracePairingData
