module

public import Wormholes.PowerTensorTest
public import Wormholes.PartialTrace

/-!
# Partial trace on permutation operators of a simple tensor power

Closing the leading factor deletes it from the permutation. Its cycle
either disappears, giving the dimension, or shortens, giving the sign.
The result is an equality of supported arrows.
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

def powerPartial :
    (symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i (n+1)) →ₗ[ℂ]
    (symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :=
  let L := symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
  { toFun := fun g => L g
    map_add' := fun f g => map_add L f g
    map_smul' := fun c f => map_smul L c f }

theorem powerPartial_pairing (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n)
    (g : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i (n+1)) :
    inner ℂ ((symmetricLaws.powerHSProjector sectors i n).outKet f)
      ((symmetricLaws.powerHSProjector sectors i n).outKet (symmetricLaws.powerPartial sectors i n g)) =
    inner ℂ ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet (symmetricLaws.tensorMap (𝟙
      (sectors.rep i)) f))
      ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet g) :=
  symmetricLaws.leftTrace_pairing (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) f g

theorem powerPartial_permutation (j : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    symmetricLaws.powerPartial sectors i n (symmetricLaws.powerAction sectors i (n+1)
      (Equiv.Perm.decomposeFin.symm (j,σ))).hom =
      (if j = 0 then (sectors.d cylinders i : ℂ) else symmetricLaws.sign twistLaws sectors i) •
        (symmetricLaws.powerAction sectors i n σ).hom := by
  apply (symmetricLaws.powerHSProjector sectors i n).outKet_inner_ext
  intro f
  rw [symmetricLaws.powerPartial_pairing, ProjectorImage.HSProjector.outKet_smul, inner_smul_right]
  exact symmetricLaws.power_tensor_test sectors twistLaws i n j σ f

include twistLaws in
theorem powerPartial_tail (σ : Equiv.Perm (Fin n)) :
    symmetricLaws.powerPartial sectors i n (symmetricLaws.powerAction sectors i (n+1) (permTail σ)).hom =
      (sectors.d cylinders i : ℂ) • (symmetricLaws.powerAction sectors i n σ).hom := by
  have he := symmetricLaws.powerPartial_permutation sectors twistLaws i n 0 σ
  rw [ite_eq_left rfl] at he
  exact he

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
