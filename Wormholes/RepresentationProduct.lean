module

public import Wormholes.RepresentationTransport

/-!
# Tensor product, equivariance and graded exchange after a unitary equivalence
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti SuperHilbert
namespace Wormholes

universe h
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

namespace RepresentationTensor

variable {z : Γ} {hz : z * z = 1}
  (L : C ≌ UnitaryRep.{h} Γ)
  (c : ∀ X, L.counitIso.inv.app X = dagger (L.counitIso.hom.app X))
  (d : RepresentationTensor L.functor z hz)
  {X Y X' Y' : UnitaryRep.{h} Γ}

local notation "π₀" => d.pair
local notation "r" => toModel L c

def modelPair (X Y : UnitaryRep.{h} Γ) :
    HilbertPair X.space Y.space (L.functor.obj (L.inverse.obj X ⊗ L.inverse.obj Y)).space :=
  (π₀ (L.inverse.obj X) (L.inverse.obj Y)).transport (r X) (r Y)
    (LinearIsometryEquiv.refl ℂ _)

local notation "modelPair" => modelPair L c d

theorem modelPair_pure (x : X.space) (y : Y.space) :
    (modelPair X Y).pure x y =
      (π₀ (L.inverse.obj X) (L.inverse.obj Y)).pure (r X x) (r Y y) := rfl

theorem modelPair_diagonal (g : Γ) (x : X.space) (y : Y.space) :
    (L.functor.obj (L.inverse.obj X ⊗ L.inverse.obj Y)).ρ g ((modelPair X Y).pure x y) =
      (modelPair X Y).pure (X.ρ g x) (Y.ρ g y) := by
  rw [modelPair_pure, modelPair_pure, toModel_action, toModel_action, d.diagonal]

theorem modelPair_natural (f : X ⟶ X') (g : Y ⟶ Y') (x : X.space) (y : Y.space) :
    (L.functor.map (L.inverse.map f ⊗ₘ L.inverse.map g)).val ((modelPair X Y).pure x y) =
      (modelPair X' Y').pure (f.val x) (g.val y) := by
  rw [modelPair_pure, modelPair_pure, d.natural, toModel_natural, toModel_natural]

theorem modelPair_swap (p q : Bool) (x : X.space) (y : Y.space)
    (hx : (X.grading z hz).Homogeneous p x) (hy : (Y.grading z hz).Homogeneous q y) :
    (L.functor.map (β_ (L.inverse.obj X) (L.inverse.obj Y)).hom).val ((modelPair X Y).pure x y) =
      (if p && q then (-1 : ℂ) else 1) • (modelPair Y X).pure y x := by
  rw [modelPair_pure, modelPair_pure]
  exact d.swap _ _ p q _ _ (toModel_homogeneous L c hx) (toModel_homogeneous L c hy)

theorem modelPair_forward (A B : C) (x : (L.functor.obj A).space) (y : (L.functor.obj B).space) :
    (L.functor.map (L.unitIso.inv.app A ⊗ₘ L.unitIso.inv.app B)).val
      ((modelPair (L.functor.obj A) (L.functor.obj B)).pure x y) = (π₀ A B).pure x y := by
  erw [modelPair_pure, d.natural (L.unitIso.inv.app A) (L.unitIso.inv.app B),
    fromModel_toModel, fromModel_toModel]
  rfl

end RepresentationTensor
end Wormholes
