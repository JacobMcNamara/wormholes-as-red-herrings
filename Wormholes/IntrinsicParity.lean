module

public import Wormholes.BoundaryOperators
public import Wormholes.SimpleCorners

/-!
# Intrinsic parity of a minimal projection

A natural involutive boundary twist acts as a scalar on every regularly
represented minimal projection. Its scalar squares to one. This argument
uses the source regular representation and does not require a QFT realization.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)

/-- Source naturality extends to composition of completed Hilbert arrows. -/
theorem postUnitary_natural_compose {A X : Obj} (u : boundaryOps.Iso A A)
    (hnat : ∀ (Y : Obj) (f : bordisms.Hom A A) (g : bordisms.Hom Y A),
      boundaryOps.post u (bordisms.comp f g) = bordisms.comp f (boundaryOps.post u g))
    (a : bordisms.HSHom partitionFunction A A) (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction X u (compose partitionFunction traceFolds X A A a x) =
      compose partitionFunction traceFolds X A A a (ketBoundaryIsos.postUnitary partitionFunction X u x) := by
  induction a using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul c x hx => simp only [map_smul, hx]
    | hket g =>
      change ketBoundaryIsos.postUnitary partitionFunction X u (compose partitionFunction traceFolds X A A
        (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g)) =
        compose partitionFunction traceFolds X A A (bordisms.ket partitionFunction f)
          (ketBoundaryIsos.postUnitary partitionFunction X u (bordisms.ket partitionFunction g))
      rw [compose_ket, ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, compose_ket, hnat]

/-- An involution on source labels induces an involution on the completed space. -/
theorem postUnitary_involutive {A X : Obj} (u : boundaryOps.Iso A A)
    (hinvol : ∀ f : bordisms.Hom X A, boundaryOps.post u (boundaryOps.post u f) = f) :
    Function.Involutive (ketBoundaryIsos.postUnitary partitionFunction X u) := by
  intro x
  induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hket f =>
    change ketBoundaryIsos.postUnitary partitionFunction X u (ketBoundaryIsos.postUnitary partitionFunction X u
      (bordisms.ket partitionFunction f)) = bordisms.ket partitionFunction f
    rw [ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, hinvol]

include gluing in
/-- A minimal projection has a definite intrinsic twist scalar, whose square
is one. Neither its scalar nor its parity is assumed as input. -/
theorem sector_twist {A : Obj}
    (hinvol : ∀ (X : Obj) (f : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist A) (boundaryOps.post (boundaryOps.twist A) f) = f)
    (hnat : ∀ (X : Obj) (f : bordisms.Hom A A) (g : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist A) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
        (boundaryOps.twist A) g))
    {leftFamily₁ : bordisms.LeftFamily partitionFunction A A} (hp : MinimalProjector partitionFunction
      traceFolds leftFamily₁)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily₁) :
    ∃ e : ℂ, e ^ 2 = 1 ∧ ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a := by
  let leftFamily₂ : bordisms.LeftFamily partitionFunction A A :=
    fun X => (ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X).comp (leftFamily₁ X)
  have hcomm (X : Obj) (x : bordisms.HSHom partitionFunction X A) :
      ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X (leftFamily₁ X x) =
        leftFamily₁ X (ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X x) := by
    rw [← ha]
    exact ketBoundaryIsos.postUnitary_natural_compose partitionFunction traceFolds (boundaryOps.twist A) hnat a x
  have hT : InBicommutant partitionFunction traceFolds leftFamily₂ :=
    inBicommutant_comp partitionFunction traceFolds hp.1.mem (ketBoundaryIsos.postFamily_mem partitionFunction
      gluing traceFolds (boundaryOps.twist A))
  have hsupport : Supported leftFamily₁ leftFamily₂ := by
    constructor
    · intro X x
      change leftFamily₁ X (ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X
        (leftFamily₁ X x)) =
        ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X (leftFamily₁ X x)
      rw [← hcomm, hp.1.idem]
    · intro X x
      change ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X (leftFamily₁ X
        (leftFamily₁ X x)) =
        ketBoundaryIsos.postFamily partitionFunction (boundaryOps.twist A) X (leftFamily₁ X x)
      rw [hp.1.idem]
  obtain ⟨e, he⟩ := minimal_corner_scalar partitionFunction traceFolds cylinders hp hT hsupport
  have hfix : leftFamily₁ A a = a :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds hp.1 hp.1.under_self hp.1 ha).trans ha.symm)
  have hscalar : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a := by
    have he' := congrArg (fun leftFamily₃ : bordisms.LeftFamily partitionFunction A A => leftFamily₃ A a) he
    change ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) (leftFamily₁ A a) =
      e • leftFamily₁ A a at he'
    simpa only [hfix] using he'
  have hane : a ≠ 0 := by
    intro hz
    apply hp.2.1
    rw [← ha, hz]
    funext X
    simp [regularL]
  refine ⟨e, ?_, hscalar⟩
  apply smul_left_injective ℂ hane
  have hi := ketBoundaryIsos.postUnitary_involutive partitionFunction (boundaryOps.twist A) (hinvol A) a
  rw [hscalar, map_smul, hscalar, smul_smul] at hi
  simpa only [pow_two, one_smul] using hi

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
