module

public import Wormholes.HSProjectorSupport
public import Wormholes.HSProjectorOperations

/-!
# Restricting a unitary of completed arrows to supported hom spaces

Intertwining the two simultaneous compressions suffices. This gives
a complex linear equivalence without choosing any decompositions into simple summands.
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

variable {X' Y' : ProjectorImage bordisms partitionFunction traceFolds} (x' : X'.HSProjector)
  (y' : Y'.HSProjector)

def compression (a : bordisms.HSHom partitionFunction X.obj Y.obj) : bordisms.HSHom partitionFunction X.obj
    Y.obj :=
  compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _ y.ket a) x.ket

def restrictKet (a : bordisms.HSHom partitionFunction X.obj Y.obj) (ha : x.compression y a = a) : X ⟶ Y :=
  x.ketHom y a ((x.supported_iff y cylinders a).mpr ha).1 ((x.supported_iff y cylinders a).mpr ha).2

theorem outKet_restrictKet (a : bordisms.HSHom partitionFunction X.obj Y.obj) (ha : x.compression y a = a) :
    x.outKet (x.restrictKet y cylinders a ha) = a :=
  x.outKet_ketHom y cylinders _ _ _

variable (e : bordisms.HSHom partitionFunction X.obj Y.obj ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction X'.obj Y'.obj)
    (he : ∀ a, e (x.compression y a) = x'.compression y' (e a))

include he in
theorem inverse_compression (b : bordisms.HSHom partitionFunction X'.obj Y'.obj) :
    e.symm (x'.compression y' b) = x.compression y (e.symm b) := by
  apply e.injective
  rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

def carry (f : X ⟶ Y) : X' ⟶ Y' :=
  x'.restrictKet y' cylinders (e (x.outKet f))
    ((he _).symm.trans (congrArg e (x.compression_outKet y cylinders f)))

theorem outKet_carry (f : X ⟶ Y) : x'.outKet (x.carry y cylinders x' y' e he f) = e (x.outKet f) :=
  x'.outKet_restrictKet y' cylinders _ _

def carryEquiv : (X ⟶ Y) ≃ₗ[ℂ] (X' ⟶ Y') where
  toFun := x.carry y cylinders x' y' e he
  invFun := x'.carry y' cylinders x y e.symm (x.inverse_compression y x' y' e he)
  left_inv f := by
    apply x.outKet_injective
    rw [outKet_carry, outKet_carry, LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    apply x'.outKet_injective
    rw [outKet_carry, outKet_carry, LinearIsometryEquiv.apply_symm_apply]
  map_add' f g := by
    apply x'.outKet_injective
    simp only [outKet_carry, outKet_add, map_add]
  map_smul' c f := by
    apply x'.outKet_injective
    simp only [outKet_carry, outKet_smul, map_smul, RingHom.id_apply]

theorem outKet_carryEquiv (f : X ⟶ Y) :
    x'.outKet (x.carryEquiv y cylinders x' y' e he f) = e (x.outKet f) :=
  x.outKet_carry y cylinders x' y' e he f

theorem carryEquiv_inner (f g : X ⟶ Y) :
    inner ℂ (x'.outKet (x.carryEquiv y cylinders x' y' e he f))
      (x'.outKet (x.carryEquiv y cylinders x' y' e he g)) = inner ℂ (x.outKet f) (x.outKet g) := by
  rw [outKet_carryEquiv, outKet_carryEquiv, LinearIsometryEquiv.inner_map_map]

end ProjectorImage.HSProjector
end Wormholes.TracePairingData
