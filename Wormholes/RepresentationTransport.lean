module

public import Wormholes.RepresentationTensor
public import WStar.UnitaryTransport

/-!
# Coherent vectors in transported tensor products of unitary representations
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti SuperHilbert
namespace Wormholes

universe h
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {C : Type*} [Category* C]

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

namespace RepresentationTensor

variable {z : Γ} {hz : z * z = 1}
  (L : C ≌ UnitaryRep.{h} Γ)
  (c : ∀ X, L.counitIso.inv.app X = dagger (L.counitIso.hom.app X))
  {X Y X' Y' : UnitaryRep.{h} Γ}

def toModel (X : UnitaryRep.{h} Γ) : X.space ≃ₗᵢ[ℂ] (L.functor.obj (L.inverse.obj X)).space :=
  HilbertCat.linearIsometryEquivOfUnitary _
    ((UnitaryRep.forget Γ).map_isUnitary
      ((L.counitIso.app X).symm.isUnitary_hom_iff.mpr
        (by change dagger (L.counitIso.inv.app X) = L.counitIso.hom.app X
            rw [c, dagger_dagger])))

local notation "r" => toModel L c

theorem toModel_apply (x : X.space) : r X x = (L.counitIso.inv.app X).val x := by
  unfold toModel
  exact HilbertCat.linearIsometryEquivOfUnitary_apply _ _ _

theorem toModel_action (g : Γ) (x : X.space) : r X (X.ρ g x) = (L.functor.obj (L.inverse.obj X)).ρ g
    (r X x) := by
  rw [toModel_apply, toModel_apply]
  exact (L.counitIso.inv.app X).property g x

theorem toModel_homogeneous {p : Bool} {x : X.space} (hx : (X.grading z hz).Homogeneous p x) :
    ((L.functor.obj (L.inverse.obj X)).grading z hz).Homogeneous p (r X x) := by
  rw [toModel_apply]
  exact UnitaryRep.map_homogeneous z hz (L.counitIso.inv.app X) hx

theorem toModel_natural (f : X ⟶ Y) (x : X.space) :
    (L.functor.map (L.inverse.map f)).val (r X x) = r Y (f.val x) := by
  rw [toModel_apply, toModel_apply]
  exact congrArg (fun u : X ⟶ L.functor.obj (L.inverse.obj Y) => u.val x) (L.counitIso.inv.naturality f).symm

theorem fromModel_toModel (A : C) (x : (L.functor.obj A).space) :
    (L.functor.map (L.unitIso.inv.app A)).val (r (L.functor.obj A) x) = x := by
  rw [toModel_apply]
  have eq : L.counitIso.inv.app (L.functor.obj A) ≫ L.functor.map (L.unitIso.inv.app A) = 𝟙 _ := by
    change _ ≫ L.functor.map (L.unitInv.app A) = _
    rw [← L.counit_app_functor]
    exact L.counitIso.inv_hom_id_app _
  exact congrArg (fun u : L.functor.obj A ⟶ L.functor.obj A => u.val x) eq

theorem toModel_image (A : C) (x : (L.functor.obj A).space) :
    (L.functor.map (L.unitIso.hom.app A)).val x = r (L.functor.obj A) x := by
  rw [toModel_apply]
  have eq : L.functor.map (L.unitIso.hom.app A) = L.counitIso.inv.app (L.functor.obj A) := by
    erw [← cancel_mono (L.counitIso.hom.app (L.functor.obj A)),
      L.functor_unitIso_comp, Iso.inv_hom_id_app]
    rfl
  rw [eq]

end RepresentationTensor
end Wormholes
