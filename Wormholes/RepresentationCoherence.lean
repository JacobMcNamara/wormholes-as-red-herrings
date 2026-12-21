module

public import Wormholes.RepresentationProduct

/-!
# Unit and associator formulas on transported pure tensors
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

local notation "r" => toModel L c
local notation "modelPair" => modelPair L c d

theorem modelPair_left (x : X.space) :
    (L.functor.map ((λ_ (L.inverse.obj X)).inv ≫
      L.unitIso.hom.app (𝟙_ C) ▷ L.inverse.obj X)).val (r X x) =
      (modelPair (L.functor.obj (𝟙_ C)) X).pure (d.unit 1) x := by
  rw [modelPair_pure, ← tensorHom_id, L.functor.map_comp, UnitaryRep.comp_val,
    ContinuousLinearMap.comp_apply, d.left]
  erw [d.natural (L.unitIso.hom.app (𝟙_ C)) (𝟙 (L.inverse.obj X)), L.functor.map_id,
    toModel_image]
  rfl

theorem modelPair_right (x : X.space) :
    (L.functor.map ((ρ_ (L.inverse.obj X)).inv ≫
      L.inverse.obj X ◁ L.unitIso.hom.app (𝟙_ C))).val (r X x) =
      (modelPair X (L.functor.obj (𝟙_ C))).pure x (d.unit 1) := by
  rw [modelPair_pure, ← id_tensorHom, L.functor.map_comp, UnitaryRep.comp_val,
    ContinuousLinearMap.comp_apply, d.right]
  erw [d.natural (𝟙 (L.inverse.obj X)) (L.unitIso.hom.app (𝟙_ C)), L.functor.map_id,
    toModel_image]
  rfl

theorem modelPair_assoc {V : UnitaryRep.{h} Γ} (x : X.space) (y : Y.space) (v : V.space) :
    (L.functor.map
      (L.unitIso.inv.app (L.inverse.obj X ⊗ L.inverse.obj Y) ▷ L.inverse.obj V ≫
        (α_ (L.inverse.obj X) (L.inverse.obj Y) (L.inverse.obj V)).hom ≫
        L.inverse.obj X ◁ L.unitIso.hom.app (L.inverse.obj Y ⊗ L.inverse.obj V))).val
      ((modelPair (L.functor.obj (L.inverse.obj X ⊗ L.inverse.obj Y)) V).pure
        ((modelPair X Y).pure x y) v) =
      (modelPair X (L.functor.obj (L.inverse.obj Y ⊗ L.inverse.obj V))).pure
        x ((modelPair Y V).pure y v) := by
  simp only [modelPair_pure, ← tensorHom_id, ← id_tensorHom, L.functor.map_comp,
    UnitaryRep.comp_val, ContinuousLinearMap.comp_apply]
  erw [d.natural, L.functor.map_id,
    fromModel_toModel, d.assoc, d.natural, L.functor.map_id, toModel_image]
  rfl

end RepresentationTensor
end Wormholes
