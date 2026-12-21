module

public import Wormholes.HSProjectorLaws

/-!
# Supported arrows from completed bordisms

For represented projections the two support equations on the full
regular multiplier can be checked on a single completed bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace ProjectorImage.HSProjector

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
  (cylinders : bordisms.CylinderSemigroup)

/-- An arrow supported at both endpoints. -/
def ketHom (a : bordisms.HSHom partitionFunction X.obj Y.obj)
    (hx : compose partitionFunction traceFolds _ _ _ a x.ket = a)
    (hy : compose partitionFunction traceFolds _ _ _ y.ket a = a) : X ⟶ Y := by
  refine ⟨regularL partitionFunction traceFolds a, regularL_inBicommutant partitionFunction traceFolds a, ?_, ?_⟩
  · intro B b
    rw [← y.eq]
    change compose partitionFunction traceFolds B _ _ y.ket (compose partitionFunction traceFolds _ _ _ a b) = _
    rw [← compose_assoc, hy]
    rfl
  · intro B b
    rw [← x.eq]
    change compose partitionFunction traceFolds B _ _ a (compose partitionFunction traceFolds _ _ _ x.ket b) = _
    rw [← compose_assoc, hx]
    rfl

include cylinders in
theorem outKet_ketHom (a : bordisms.HSHom partitionFunction X.obj Y.obj)
    (hx : compose partitionFunction traceFolds _ _ _ a x.ket = a)
    (hy : compose partitionFunction traceFolds _ _ _ y.ket a = a) :
    x.outKet (x.ketHom y a hx hy) = a :=
  regularL_injective partitionFunction traceFolds cylinders (x.outKet_regular _)

include cylinders in
/-- The two support identities together are equivalent to the single
condition that simultaneous compression fixes the arrow. -/
theorem supported_iff (a : bordisms.HSHom partitionFunction X.obj Y.obj) :
    (compose partitionFunction traceFolds _ _ _ a x.ket = a ∧ compose partitionFunction traceFolds _ _ _
      y.ket a = a) ↔
      compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ y.ket a) x.ket =
        a := by
  constructor
  · rintro ⟨hx,hy⟩
    rw [hy,hx]
  · intro h
    constructor
    · conv_lhs => lhs; rw [← h]
      rw [compose_assoc, x.idem cylinders, h]
    · conv_lhs => rhs; rw [← h]
      rw [← compose_assoc, ← compose_assoc, y.idem cylinders, h]

include cylinders in
theorem compression_outKet (f : X ⟶ Y) :
    compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ y.ket
      (x.outKet f)) x.ket = x.outKet f :=
  (x.supported_iff y cylinders _).mp ⟨x.outKet_compose_ket cylinders f,
    y.support_in cylinders f _ (x.outKet_regular f)⟩

end ProjectorImage.HSProjector
end Wormholes.TracePairingData
