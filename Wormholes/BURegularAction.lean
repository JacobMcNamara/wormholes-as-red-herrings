module

public import Wormholes.BUExtendedFunctor
public import Wormholes.BUBoundaryBlocks

/-!
# The regular action on the extended boundary spaces

For a fixed input vector, the action of a completed bordism varies
continuously and linearly with its ket in the regular Hilbert space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)
  {A B : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)

attribute [local instance] boundaryHomGroup boundaryHomSpace
attribute [local irreducible] embedding extendedMap

/-- The left regular representation is a contraction on completed hom spaces. -/
def regularHom (A B : Obj) :
    bordisms.HSHom partitionFunction A B →L[ℂ] (d[A] ⟶ d[B]) :=
  ({ toFun := vNOfHS partitionFunction traceFolds (A := A) (B := B)
     map_add' u v := by
       apply Subtype.ext
       funext C
       exact map_add (compose partitionFunction traceFolds C A B) u v
     map_smul' c u := by
       apply Subtype.ext
       funext C
       exact map_smul (compose partitionFunction traceFolds C A B) c u } :
    bordisms.HSHom partitionFunction A B →ₗ[ℂ] (d[A] ⟶ d[B])).mkContinuous 1
      (fun u => (vNOfHS_norm_le partitionFunction traceFolds u).trans_eq (one_mul _).symm)

/-- Evaluate the regular representation at a fixed boundary vector. -/
def regularAction (x : extendedSpace sectors cylinders (embedding.{w}.obj d[A])) :
    bordisms.HSHom partitionFunction A B →L[ℂ] extendedSpace sectors cylinders (embedding.{w}.obj d[B]) :=
  let i := (boundaryHomEquiv.{w} d[A] d[B]).toLinearIsometry.toContinuousLinearMap
  let ρ := (extendedHom sectors cylinders (embedding.{w}.obj d[A])
    (embedding.{w}.obj d[B])).toContinuousLinearMap
  (ρ.flip x).comp (i.comp (regularHom (partitionFunction := partitionFunction) (traceFolds := traceFolds) A B))

theorem regularAction_apply (x : extendedSpace sectors cylinders (embedding.{w}.obj d[A]))
    (u : bordisms.HSHom partitionFunction A B) :
    regularAction sectors cylinders (B := B) x u =
      extendedMap sectors cylinders (embedding.{w}.map (X := d[A]) (Y := d[B])
        (vNOfHS partitionFunction traceFolds u)) x :=
  rfl

theorem regularAction_norm_le (x : extendedSpace sectors cylinders (embedding.{w}.obj d[A])) :
    ‖regularAction sectors cylinders (B := B) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (regularAction sectors cylinders (B := B) x) (norm_nonneg x)
  intro u
  rw [regularAction_apply, mul_comm]
  refine (ContinuousLinearMap.le_opNorm (extendedMap sectors cylinders _) x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [extendedMap_norm, embedding_norm]
  exact vNOfHS_norm_le partitionFunction traceFolds u

end Wormholes.TracePairingData.CBU
