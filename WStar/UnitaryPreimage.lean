module

public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Unitary equivalences from specified object preimages

Choosing unitary representatives in the essential image of a fully
faithful dagger functor yields an inverse preserving the dagger, with
unitary unit and counit. The representatives need not be canonical.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.UnitaryPreimage

variable {C D : Type*} [Category* C] [Category* D]
  {F : C ⥤ D} (h : F.FullyFaithful) (preimageObj : D → C) (e : ∀ Y, F.obj (preimageObj Y) ≅ Y)

/-- Transport along the specified comparison isomorphisms. -/
@[implicit_reducible] def inverse : D ⥤ C where
  obj := preimageObj
  map {X Y} f := h.preimage ((e X).hom ≫ f ≫ (e Y).inv)
  map_id _ := h.map_injective (by simp)
  map_comp _ _ := h.map_injective (by simp)

def equivalence : C ≌ D where
  functor := F
  inverse := inverse h preimageObj e
  unitIso := NatIso.ofComponents (fun X => (h.preimageIso (e (F.obj X))).symm)
    (fun _ => h.map_injective (by simp [inverse]))
  counitIso := NatIso.ofComponents e (by simp [inverse])
  functor_unitIso_comp X := by
    change F.map (h.preimage (e (F.obj X)).inv) ≫ (e (F.obj X)).hom = _
    rw [h.map_preimage, Iso.inv_hom_id]

variable [DaggerCategory C] [DaggerCategory D] [F.PreservesDagger]
  (he : ∀ Y, (e Y).inv = dagger (e Y).hom)

include he in
theorem inverse_dagger : (inverse h preimageObj e).PreservesDagger where
  map_dagger {X Y} f := by
    apply h.map_injective
    change F.map (h.preimage _) = F.map (dagger (h.preimage _))
    rw [F.map_dagger, h.map_preimage, h.map_preimage, dagger_comp, dagger_comp,
      he Y, he X, dagger_dagger, Category.assoc]

include he in
theorem unit_unitary (X : C) :
    (equivalence h preimageObj e).unitIso.inv.app X =
      dagger ((equivalence h preimageObj e).unitIso.hom.app X) := by
  apply h.map_injective
  change F.map (h.preimage (e (F.obj X)).hom) = F.map (dagger (h.preimage (e (F.obj X)).inv))
  rw [F.map_dagger, h.map_preimage, h.map_preimage, he, dagger_dagger]

omit [DaggerCategory C] [F.PreservesDagger] in
include he in
theorem counit_unitary (Y : D) :
    (equivalence h preimageObj e).counitIso.inv.app Y =
      dagger ((equivalence h preimageObj e).counitIso.hom.app Y) :=
  he Y

end WStar.UnitaryPreimage
