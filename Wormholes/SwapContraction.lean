module

public import Wormholes.BoundaryOperators
public import Wormholes.PartialActionAlgebra
public import Wormholes.Projectors

/-!
# Swap contraction on completed bordism spaces

A geometric closed Gram identity for a boundary swap extends continuously
to four arbitrary Hilbert arrows. For a projection representative on which
the twist is scalar, the contraction reduces to that scalar times the
corresponding partial projection action.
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
  {A B : Obj}

/-- Extend the geometric swap contraction to four completed arrows. -/
theorem tensor_swap_inner
    (u : boundaryOps.Iso (disjointUnion.obj A (disjointUnion.obj A B))
      (disjointUnion.obj A (disjointUnion.obj A B)))
    (hu : ∀ (f g : bordisms.Hom A A) (x y : bordisms.Hom (disjointUnion.obj A B) (disjointUnion.obj A B)),
      bordisms.tracePairing (disjointUnion.pair f x) (boundaryOps.post u (disjointUnion.pair g y)) =
        bordisms.tracePairing x (ketBoundaryIsos.partialComposition.composeLeft (bordisms.comp
          (boundaryOps.post (boundaryOps.twist A) g) (bordisms.dag f)) y))
    (f g : bordisms.HSHom partitionFunction A A) (x y : bordisms.HSHom partitionFunction (disjointUnion.obj
      A B) (disjointUnion.obj A B)) :
    inner ℂ (disjointUnion.tensor partitionFunction A A (disjointUnion.obj A B) (disjointUnion.obj A B) f x)
      (ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj A (disjointUnion.obj A B)) u
        (disjointUnion.tensor partitionFunction A A (disjointUnion.obj A B) (disjointUnion.obj A B) g y)) =
      inner ℂ x (ketBoundaryIsos.partialComposition.legL partitionFunction
        (regularL partitionFunction traceFolds (compose partitionFunction traceFolds A A A
          (ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) g)
          (bordisms.dagger partitionFunction f))) B (disjointUnion.obj A B) y) := by
  simp only [TensorData.PartialComposition.legL_apply, regularL]
  induction f using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd f₁ f₂ h₁ h₂ =>
    simp only [map_add, add_apply, inner_add_left, inner_add_right, h₁, h₂]
  | hsmul c f h =>
    simp only [map_smul, smul_apply, map_smulₛₗ, inner_smul_left, inner_smul_right, h]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction A A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd g₁ g₂ h₁ h₂ =>
      simp only [map_add, add_apply, inner_add_right, h₁, h₂]
    | hsmul c g h =>
      simp only [map_smul, smul_apply, inner_smul_right, h]
    | hket g =>
      induction x using (bordisms.homKernel partitionFunction (disjointUnion.obj A B)
        (disjointUnion.obj A B)).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
      | hsmul c x h => simp only [map_smul, inner_smul_left, h]
      | hket x =>
        induction y using (bordisms.homKernel partitionFunction (disjointUnion.obj A B)
          (disjointUnion.obj A B)).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
        | hsmul c y h => simp only [map_smul, inner_smul_right, h]
        | hket y =>
          rw [disjointUnion.tensor_ket, disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket,
            ketBoundaryIsos.postUnitary_ket,
            bordisms.dagger_ket, compose_ket, ketBoundaryIsos.partialComposition.rightOutputUnitary_ket,
              compose_ket,
            ketBoundaryIsos.partialComposition.rightOutputUnitary_symm_ket, bordisms.overlap, bordisms.overlap]
          exact congrArg partitionFunction.ζ (hu f g x y)

/-- For a projector on which θ_A acts by the scalar e, the contraction
is e times the matrix coefficient of the projector acting on the A factor. -/
theorem tensor_swap_inner_projector
    (u : boundaryOps.Iso (disjointUnion.obj A (disjointUnion.obj A B))
      (disjointUnion.obj A (disjointUnion.obj A B)))
    (hu : ∀ (f g : bordisms.Hom A A) (x y : bordisms.Hom (disjointUnion.obj A B) (disjointUnion.obj A B)),
      bordisms.tracePairing (disjointUnion.pair f x) (boundaryOps.post u (disjointUnion.pair g y)) =
        bordisms.tracePairing x (ketBoundaryIsos.partialComposition.composeLeft (bordisms.comp
          (boundaryOps.post (boundaryOps.twist A) g) (bordisms.dag f)) y))
    {leftFamily : bordisms.LeftFamily partitionFunction A A} (hp : IsProjector partitionFunction traceFolds
      leftFamily)
    {a : bordisms.HSHom partitionFunction A A} (ha : regularL partitionFunction traceFolds a = leftFamily)
    (e : ℂ) (he : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a)
    (x y : bordisms.HSHom partitionFunction (disjointUnion.obj A B) (disjointUnion.obj A B)) :
    inner ℂ (disjointUnion.tensor partitionFunction A A (disjointUnion.obj A B) (disjointUnion.obj A B) a x)
      (ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj A (disjointUnion.obj A B)) u
        (disjointUnion.tensor partitionFunction A A (disjointUnion.obj A B) (disjointUnion.obj A B) a y)) =
      e * inner ℂ x (ketBoundaryIsos.partialComposition.legL partitionFunction leftFamily B
        (disjointUnion.obj A B) y) := by
  have hd : regularL partitionFunction traceFolds (bordisms.dagger partitionFunction a) = leftFamily := by
    funext X
    change compose partitionFunction traceFolds X A A (bordisms.dagger partitionFunction a) = leftFamily X
    rw [← compose_adjoint]
    change (regularL partitionFunction traceFolds a X).adjoint = leftFamily X
    rw [ha, hp.self]
  have he' : regularL partitionFunction traceFolds (e • a) = e • leftFamily := by
    funext X
    change compose partitionFunction traceFolds X A A (e • a) = e • leftFamily X
    rw [map_smul]
    exact congrArg (fun T => e • T) (congrFun ha X)
  have hproduct : regularL partitionFunction traceFolds
      (compose partitionFunction traceFolds A A A (ketBoundaryIsos.postUnitary partitionFunction A
        (boundaryOps.twist A) a) (bordisms.dagger partitionFunction a)) = e • leftFamily := by
    rw [he, regularL_compose, he', hd]
    funext X
    ext z
    simp only [Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_apply, hp.idem]
  rw [ketBoundaryIsos.tensor_swap_inner partitionFunction traceFolds u hu, hproduct,
    ketBoundaryIsos.partialComposition.legL_smul,
    Pi.smul_apply, smul_apply, inner_smul_right]

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
