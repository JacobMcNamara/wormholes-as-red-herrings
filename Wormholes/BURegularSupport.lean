module

public import Wormholes.BUSectorKet

/-!
# Restriction to an occurrence of a sector

A projection ket represents the target projection of each occurrence.
Precompose this vector by the given bounded morphism. Its inner products
are supported on that same projection.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

attribute [local irreducible] regularMap

include cylinders in
theorem inner_of_regular_support {p : bordisms.HSHom partitionFunction B B}
    (hp : dagger (regularMap.{w} partitionFunction traceFolds B B p) = regularMap partitionFunction traceFolds
      B B p)
    (x y z : bordisms.HSHom partitionFunction A B)
    (hx : regularMap.{w} partitionFunction traceFolds A B x ≫ regularMap partitionFunction traceFolds B B p =
      regularMap partitionFunction traceFolds A B x)
    (hy : regularMap.{w} partitionFunction traceFolds A B y ≫ regularMap partitionFunction traceFolds B B p =
      regularMap partitionFunction traceFolds A B z) :
    inner ℂ x y = inner ℂ x z := by
  have he : bordisms.dagger partitionFunction p = p :=
    regularMap_injective.{w} cylinders partitionFunction traceFolds B B ((regularMap_dagger p).trans hp)
  have h₁ : compose partitionFunction traceFolds A B B p x = x :=
    regularMap_injective.{w} cylinders partitionFunction traceFolds A B ((regularMap_comp x p).trans hx)
  have h₂ : compose partitionFunction traceFolds A B B p y = z :=
    regularMap_injective.{w} cylinders partitionFunction traceFolds A B ((regularMap_comp y p).trans hy)
  have h := (compose partitionFunction traceFolds A B B p).adjoint_inner_right x y
  rw [compose_adjoint, he, h₁, h₂] at h
  exact h.symm

namespace SectorIn

variable (i : SectorIn (ofProjector.{w} (identityProjector partitionFunction traceFolds B)))

def rangeKet : bordisms.HSHom partitionFunction B B := (i.exists_range_ket cylinders).choose

theorem rangeKet_regular : regularMap.{w} partitionFunction traceFolds B B (i.rangeKet cylinders) = i.range :=
  (i.exists_range_ket cylinders).choose_spec.1.symm

theorem rangeKet_norm : ‖i.rangeKet cylinders‖ ^ 2 = i.obj.dimension cylinders i.minimal :=
  (i.exists_range_ket cylinders).choose_spec.2

variable (f : ofProjector.{w} (identityProjector partitionFunction traceFolds A) ⟶
  ofProjector (identityProjector partitionFunction traceFolds B))

/-- The range component of an arbitrary bounded arrow is always a vector. -/
def component : bordisms.HSHom partitionFunction A B :=
  bordisms.dagger partitionFunction ((imageCompress (dagger f)).val B (bordisms.dagger partitionFunction
    (i.rangeKet cylinders)))

theorem component_regular :
    regularMap.{w} partitionFunction traceFolds A B (i.component cylinders f) = f ≫ i.range := by
  unfold component
  erw [regularMap_pre, rangeKet_regular]

theorem component_inner {y z : bordisms.HSHom partitionFunction A B}
    (hy : regularMap.{w} partitionFunction traceFolds A B y ≫ i.range = regularMap partitionFunction traceFolds
      A B z) :
    inner ℂ (i.component cylinders f) y = inner ℂ (i.component cylinders f) z := by
  apply inner_of_regular_support.{w} cylinders (p := i.rangeKet cylinders)
  · rw [rangeKet_regular, self]
  · rw [rangeKet_regular, component_regular, Category.assoc, idempotent]
  · rwa [rangeKet_regular]

end SectorIn

end Wormholes.TracePairingData.CBU
