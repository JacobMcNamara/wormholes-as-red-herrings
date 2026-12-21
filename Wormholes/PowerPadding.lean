module

public import Wormholes.PowerPartial
public import Wormholes.WordTracePairing
public import Wormholes.ActionIntertwine

/-!
# Padding and partial trace preserve the paired permutation spaces

Both operations act on the actual supported arrows in the source.
For each permutation the resulting pair is a multiple of a single
generating pair, even when the sector is odd.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

def powerPad :
    (symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) →ₗ[ℂ]
      (symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i (n+1)) where
  toFun f := symmetricLaws.tensorMap (𝟙 (sectors.rep i)) f
  map_add' f g := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_add_right partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing _ f g
  map_smul' c f := by
    rw [RingHom.id_apply]
    exact symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_right partitionFunction traceFolds
      cylinders symmetricLaws.coherent.gluing c _ f

theorem powerPad_pair (σ : Equiv.Perm (Fin n)) :
    (wordPad (sectors.d cylinders i) n ((symmetricLaws.wordAction sectors twistLaws i n).mat σ),
      symmetricLaws.powerPad sectors i n ((symmetricLaws.tracedPower sectors twistLaws i n).act σ)) ∈
      Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i (n+1)).pairs := by
  apply Submodule.subset_span
  exact ⟨permTail σ, Prod.ext (gradedWord_tail (symmetricLaws.sign twistLaws sectors i)
    (sectors.d cylinders i) n σ)
    (symmetricLaws.powerAction_tail sectors i n σ)⟩

theorem powerPartial_pair (σ : Equiv.Perm (Fin (n+1))) :
    (wordPartial (sectors.d cylinders i) n ((symmetricLaws.wordAction sectors twistLaws i (n+1)).mat σ),
      symmetricLaws.powerPartial sectors i n ((symmetricLaws.tracedPower sectors twistLaws i (n+1)).act σ)) ∈
      Submodule.span ℂ (symmetricLaws.tracedPower sectors twistLaws i n).pairs := by
  obtain ⟨⟨j,τ⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := n)).symm.surjective σ
  let c := if j = 0 then (sectors.d cylinders i : ℂ) else symmetricLaws.sign twistLaws sectors i
  let p := ((symmetricLaws.wordAction sectors twistLaws i n).mat τ,(symmetricLaws.tracedPower sectors twistLaws
    i n).act τ)
  have hp : p ∈ (symmetricLaws.tracedPower sectors twistLaws i n).pairs := ⟨τ, rfl⟩
  have he : (wordPartial (sectors.d cylinders i) n ((symmetricLaws.wordAction sectors twistLaws i (n+1)).mat
      (Equiv.Perm.decomposeFin.symm (j,τ))),
      symmetricLaws.powerPartial sectors i n ((symmetricLaws.tracedPower sectors twistLaws i (n+1)).act
        (Equiv.Perm.decomposeFin.symm (j,τ)))) = c • p :=
    Prod.ext (gradedWord_partial (symmetricLaws.sign twistLaws sectors i)
      (symmetricLaws.sign_sq twistLaws sectors i) (sectors.d cylinders i) n j τ)
      (symmetricLaws.powerPartial_permutation sectors twistLaws i n j τ)
  rw [he]
  exact (Submodule.span ℂ _).smul_mem c (Submodule.subset_span hp)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
