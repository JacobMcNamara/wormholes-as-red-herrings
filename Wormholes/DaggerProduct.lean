module

public import Wormholes.Composition
public import Wormholes.TracePairingDagger

/-!
# Reversal of completed bordism products

The geometric reversal law extends to arbitrary pairs of completed
morphisms. In particular, conjugating a left multiplication by the
antiunitary dagger gives a right multiplication by the reversed multiplier.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Anti-multiplicativity on the separated Hilbert completions. -/
theorem dagger_compose (g : bordisms.HSHom partitionFunction B C) (f : bordisms.HSHom partitionFunction A B) :
    bordisms.dagger partitionFunction (compose partitionFunction traceFolds A B C g f) =
      compose partitionFunction traceFolds C B A (bordisms.dagger partitionFunction f)
        (bordisms.dagger partitionFunction g) := by
  induction g using (bordisms.homKernel partitionFunction B C).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
  | hket g =>
    induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
    | hket f =>
      change bordisms.dagger partitionFunction (compose partitionFunction traceFolds A B C (bordisms.ket
        partitionFunction g) (bordisms.ket partitionFunction f)) =
        compose partitionFunction traceFolds C B A (bordisms.dagger partitionFunction (bordisms.ket
          partitionFunction f)) (bordisms.dagger partitionFunction (bordisms.ket partitionFunction g))
      rw [compose_ket, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.dagger_ket, compose_ket,
        bordisms.reverse]

/-- Dagger exchanges left and right multiplication by reversing the multiplier. -/
theorem dagger_conjugate_left (A : Obj) (g : bordisms.HSHom partitionFunction B C) :
    (bordisms.dagger partitionFunction (A := A) (B := C)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((compose partitionFunction traceFolds A B C g).comp
        (bordisms.dagger partitionFunction (A := B) (B := A)).toContinuousLinearEquiv.toContinuousLinearMap) =
      (compose partitionFunction traceFolds C B A).flip (bordisms.dagger partitionFunction g) := by
  ext x
  change bordisms.dagger partitionFunction (compose partitionFunction traceFolds A B C g (bordisms.dagger
    partitionFunction x)) =
    compose partitionFunction traceFolds C B A x (bordisms.dagger partitionFunction g)
  rw [dagger_compose, bordisms.dagger_invol]

/-- The corresponding operator equality starting with right multiplication. -/
theorem dagger_conjugate_right (C : Obj) (f : bordisms.HSHom partitionFunction A B) :
    (bordisms.dagger partitionFunction (A := A) (B := C)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((compose partitionFunction traceFolds A B C).flip f).comp
        (bordisms.dagger partitionFunction (A := C) (B := B)).toContinuousLinearEquiv.toContinuousLinearMap) =
      compose partitionFunction traceFolds C B A (bordisms.dagger partitionFunction f) := by
  ext x
  change bordisms.dagger partitionFunction (compose partitionFunction traceFolds A B C (bordisms.dagger
    partitionFunction x) f) =
    compose partitionFunction traceFolds C B A (bordisms.dagger partitionFunction f) x
  rw [dagger_compose, bordisms.dagger_invol]

end Wormholes.TracePairingData
