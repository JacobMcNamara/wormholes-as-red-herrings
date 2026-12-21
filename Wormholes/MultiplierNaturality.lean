module

public import Wormholes.LiftAlgebra

/-!
# Naturality for the double commutant

A family of bounded operators intertwining the N̂ for all bordisms
also intertwines the actions of the Hilbert spaces of morphisms and
the extensions to the double commutant. This applies to the full
Hilbert spaces, independently of whether the states M̂(1) span them.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h₁ h₂ hb₁ hb₂ e₁ e₂

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution₁ : EuclideanEvolution.{h₁} spatial partitionFunction cylinders} {evolution₂ :
    EuclideanEvolution.{h₂} spatial partitionFunction cylinders}
  (K : ∀ A B, HomKetData.{h₁,hb₁,e₁} evolution₁ A B)
  (J : ∀ A B, HomKetData.{h₂,hb₂,e₂} evolution₂ A B)
  (η : ∀ B, evolution₁.stateSpace B →L[ℂ] evolution₂.stateSpace B)

/-- Intertwining of all geometric operators extends by closed-span induction
to the action of every completed hom vector. -/
theorem action_natural_of_op_natural
    (hη : ∀ A B (f : bordisms.Hom A B),
      (η B).comp (evolution₁.op f) = (evolution₂.op f).comp (η A))
    {A B : Obj} (t : bordisms.HSHom partitionFunction A B) :
    (η B).comp ((K A B).action t) = ((J A B).action t).comp (η A) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  induction t using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    simpa only [HomKetData.action_ket, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (hη A B f) x

/-- Geometric and completed-hom naturality are equivalent. -/
theorem op_natural_iff_action_natural :
    (∀ A B (f : bordisms.Hom A B), (η B).comp (evolution₁.op f) = (evolution₂.op f).comp (η A)) ↔
    (∀ A B (t : bordisms.HSHom partitionFunction A B),
      (η B).comp ((K A B).action t) = ((J A B).action t).comp (η A)) := by
  constructor
  · intro h A B t
    exact action_natural_of_op_natural K J η h t
  · intro h A B f
    simpa only [HomKetData.action_ket] using h A B (bordisms.ket partitionFunction f)

/-- Naturality extends to every simultaneous double-commutant multiplier.
Testing on geometric endomorphism ranges is sufficient by the strong cylinder
limit, even when preparation from the empty object is not dense. -/
theorem lift_natural_of_op_natural (traceFolds : bordisms.TraceFolds)
    (hη : ∀ A B (f : bordisms.Hom A B),
      (η B).comp (evolution₁.op f) = (evolution₂.op f).comp (η A))
    {A B : Obj} {leftFamily : bordisms.LeftFamily partitionFunction A B}
      (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    (η B).comp (lift K hT) = (lift J hT).comp (η A) := by
  apply ext_on_op (evolution := evolution₁)
  intro f x
  change η B (lift K hT (evolution₁.op f x)) = lift J hT (η A (evolution₁.op f x))
  have hfx := DFunLike.congr_fun (hη A A f) x
  change η A (evolution₁.op f x) = evolution₂.op f (η A x) at hfx
  rw [lift_op, hfx, lift_op]
  exact DFunLike.congr_fun
    (action_natural_of_op_natural K J η hη (leftFamily A (bordisms.ket partitionFunction f))) x

/-- Intertwining the Euclidean evolution operators is equivalent to intertwining the
entire lifted double-commutant representation. The reverse direction tests the
regular multiplier of each geometric ket, whose lift is the original operator. -/
theorem op_natural_iff_lift_natural (traceFolds : bordisms.TraceFolds) :
    (∀ A B (f : bordisms.Hom A B), (η B).comp (evolution₁.op f) = (evolution₂.op f).comp (η A)) ↔
    (∀ A B (leftFamily : bordisms.LeftFamily partitionFunction A B) (hT : InBicommutant partitionFunction
      traceFolds leftFamily),
      (η B).comp (lift K hT) = (lift J hT).comp (η A)) := by
  constructor
  · intro h A B leftFamily hT
    exact lift_natural_of_op_natural K J η traceFolds h hT
  · intro h A B f
    have H := h A B (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
      (regularL_inBicommutant partitionFunction traceFolds (bordisms.ket partitionFunction f))
    simpa only [lift_bordism] using H

end Wormholes.TracePairingData.EuclideanEvolution
