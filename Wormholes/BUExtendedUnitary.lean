module

public import Wormholes.BUExtendedFunctor

/-!
# Unitary comparisons on extended Hilbert spaces

The inverse of a unitary comparison acts by the adjoint. A commutative
square of comparisons also commutes on vectors after reversing both
isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V U : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- The action of a unitary isomorphism on the extended Hilbert space. -/
def extendedUnitary (e : X ≅ Y) (he : e.inv = dagger e.hom) :
    extendedSpace sectors cylinders X ≃ₗᵢ[ℂ] extendedSpace sectors cylinders Y where
  toFun := extendedMap sectors cylinders e.hom
  invFun := extendedMap sectors cylinders e.inv
  left_inv x := by
    rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, Iso.hom_inv_id,
      extendedMap_id, ContinuousLinearMap.id_apply]
  right_inv y := by
    rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, Iso.inv_hom_id,
      extendedMap_id, ContinuousLinearMap.id_apply]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    change ‖extendedMap sectors cylinders e.hom x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← extendedMap_dagger, ← he, ← ContinuousLinearMap.comp_apply, ← extendedMap_comp,
      Iso.hom_inv_id, extendedMap_id, ContinuousLinearMap.id_apply,
      norm_eq_sqrt_re_inner (𝕜 := ℂ) x]

theorem extendedUnitary_apply (e : X ≅ Y) (he : e.inv = dagger e.hom)
    (x : extendedSpace sectors cylinders X) :
    extendedUnitary sectors cylinders e he x = extendedMap sectors cylinders e.hom x := rfl

theorem extendedUnitary_symm_apply (e : X ≅ Y) (he : e.inv = dagger e.hom)
    (y : extendedSpace sectors cylinders Y) :
    (extendedUnitary sectors cylinders e he).symm y = extendedMap sectors cylinders e.inv y := rfl

theorem extendedMap_iso_inv (e : X ≅ Y) (e' : V ≅ U) (f : V ⟶ X) (g : U ⟶ Y)
    (h : f ≫ e.hom = e'.hom ≫ g) (x : extendedSpace sectors cylinders U) :
    extendedMap sectors cylinders f (extendedMap sectors cylinders e'.inv x) =
      extendedMap sectors cylinders e.inv (extendedMap sectors cylinders g x) := by
  have hi : e'.inv ≫ f = g ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, hi, extendedMap_comp,
    ContinuousLinearMap.comp_apply]

end Wormholes.TracePairingData.CBU
