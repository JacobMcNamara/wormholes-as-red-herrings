module

public import Wormholes.PowerProjection
public import Wormholes.PowerIntertwines
public import Wormholes.BoundaryRestriction

/-!
# Permutation actions on tensor-power projection objects

Geometric permutations preserve each tensor-power projection. Their
restricted boundary unitaries therefore give an action on the finite
projection object, with the inverse permutation acting by the adjoint.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (i : sectors.Index) (n : ℕ)

/-- Restrict a geometric permutation to the tensor power of a simple
projection object. -/
def powerAction (σ : Equiv.Perm (Fin n)) : symmetricLaws.powerObj sectors i n ≅ symmetricLaws.powerObj sectors
    i n :=
  symmetricLaws.ketBoundaryIsos.restrictPostIso partitionFunction symmetricLaws.glue traceFolds
    (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i n)
    ((symmetricLaws.perms (sectors.rep i).obj).reorder n σ) (symmetricLaws.powerIntertwines sectors i n σ)

/-- The restricted map is the boundary permutation after the source projection. -/
@[simp]
theorem powerAction_hom_val (σ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerAction sectors i n σ).hom.val = fun A =>
      (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
        i).obj).reorder n σ) A).comp
        ((symmetricLaws.powerObj sectors i n).projector A) := rfl

theorem powerAction_unitary (σ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerAction sectors i n σ).inv =
      imageDagger partitionFunction traceFolds (symmetricLaws.powerAction sectors i n σ).hom := rfl

/-- The identity permutation acts by the identity of the projected object. -/
theorem powerAction_id : (symmetricLaws.powerAction sectors i n 1).hom = 𝟙 (symmetricLaws.powerObj sectors
    i n) := by
  apply Subtype.ext
  funext A
  ext x
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
    i).obj).reorder n 1) A
    ((symmetricLaws.powerObj sectors i n).projector A x) = (symmetricLaws.powerObj sectors i n).projector A x
  rw [(symmetricLaws.perms (sectors.rep i).obj).one]
  exact symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident _

/-- Permutation multiplication agrees with composition of the restricted maps. -/
theorem powerAction_mul (σ τ : Equiv.Perm (Fin n)) :
    (symmetricLaws.powerAction sectors i n (σ * τ)).hom =
      (symmetricLaws.powerAction sectors i n τ).hom ≫ (symmetricLaws.powerAction sectors i n σ).hom := by
  apply Subtype.ext
  funext A
  ext x
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
    i).obj).reorder n (σ * τ)) A
    ((symmetricLaws.powerObj sectors i n).projector A x) =
      symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
        i).obj).reorder n σ) A
        ((symmetricLaws.powerObj sectors i n).projector A ((symmetricLaws.powerAction sectors i n τ).hom.val
          A x))
  rw [(symmetricLaws.powerAction sectors i n τ).hom.property.2.1]
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A ((symmetricLaws.perms (sectors.rep
    i).obj).reorder n (σ * τ))
    ((symmetricLaws.powerObj sectors i n).projector A x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A ((symmetricLaws.perms (sectors.rep
        i).obj).reorder n σ)
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A ((symmetricLaws.perms (sectors.rep
          i).obj).reorder n τ)
          ((symmetricLaws.powerObj sectors i n).projector A x))
  rw [(symmetricLaws.perms (sectors.rep i).obj).mul]
  exact symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction _ _ _ (symmetricLaws.posts.comp _ _) _

/-- The adjoint of a permutation is the action of its inverse. -/
theorem powerAction_adjoint (σ : Equiv.Perm (Fin n)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.powerAction sectors i n σ).hom =
      (symmetricLaws.powerAction sectors i n σ⁻¹).hom := by
  rw [← symmetricLaws.powerAction_unitary sectors i n σ]
  apply (cancel_epi (symmetricLaws.powerAction sectors i n σ).hom).mp
  rw [Iso.hom_inv_id, ← symmetricLaws.powerAction_mul, inv_mul_cancel, symmetricLaws.powerAction_id]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
