module

public import Wormholes.SourceEnrichedPost

/-!
# Fiber inclusions and strict morphisms of presheaves

Including a fiber identifies its arrows with the total arrows over
the identity. This is compatible with strict natural transformations
of split presheaves. The image of a Cartesian lift uses precisely the
comparison between restriction and the given transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Split

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe u v u' v'

variable {C : Type u} [Category.{v} C] {T S : C}
  {F targetPresheaf : Cᵒᵖ ⥤ Cat.{v',u'}}

abbrev fiberIn (F : Cᵒᵖ ⥤ Cat.{v',u'}) (S : C) := ι F.toPseudofunctor' S

variable {x y : F.obj (op S)}

set_option backward.isDefEq.respectTransparency false in
def fiberEquiv (F : Cᵒᵖ ⥤ Cat.{v',u'}) {S : C} (x y : F.obj (op S)) :
    (x ⟶ y) ≃ {a : (fiberIn F S).obj x ⟶ (fiberIn F S).obj y // a.base = 𝟙 S} := by
  let i := (F.toPseudofunctor'.mapId ⟨op S⟩).inv.toNatTrans.app y
  let j := (F.toPseudofunctor'.mapId ⟨op S⟩).hom.toNatTrans.app y
  have hij : i ≫ j = 𝟙 _ := by
    unfold i j
    rw [← Cat.Hom₂.comp_app,Iso.inv_hom_id,Cat.Hom₂.id_app]
  have hji : j ≫ i = 𝟙 _ := by
    unfold i j
    rw [← Cat.Hom₂.comp_app,Iso.hom_inv_id,Cat.Hom₂.id_app]
  let e : (x ⟶ y) ≃ (x ⟶ (F.toPseudofunctor'.map (𝟙 S).op.toLoc).toFunctor.obj y) :=
    { toFun := fun a => a ≫ i
      invFun := fun b => b ≫ j
      left_inv := fun a => by simp only [Category.assoc,hij]; exact Category.comp_id a
      right_inv := fun a => by simp only [Category.assoc,hji]; exact Category.comp_id a }
  exact e.trans (homOverEquiv (X := (fiberIn F S).obj x) (Y := (fiberIn F S).obj y) (𝟙 S))

theorem fiberEquiv_apply (t : x ⟶ y) :
    (fiberEquiv F x y t).val = (fiberIn F S).map t := rfl

set_option backward.isDefEq.respectTransparency false in
theorem fiberIn_natural (α : F ⟶ targetPresheaf) (t : x ⟶ y) :
    (totalMap α).map ((fiberIn F S).map t) =
      (fiberIn targetPresheaf S).map ((α.app (op S)).toFunctor.map t) := by
  refine Hom.ext _ _ ?_ ?_
  · rfl
  erw [eqToHom_refl,Category.comp_id]
  let Y := (fiberIn F S).obj y
  have hi := (Hom.ext_iff _ _).mp ((totalMap α).map_id Y)
  have he := hi.2
  erw [eqToHom_refl,Category.comp_id] at he
  change (α.app (op S)).toFunctor.map (t ≫ Hom.fiber (𝟙 Y)) ≫ (eqToIso (α.naturality (𝟙 S).op)).hom.toNatTrans.app y = _
  rw [Functor.map_comp,Category.assoc]
  exact congrArg (fun u => (α.app (op S)).toFunctor.map t ≫ u) he

theorem naturality_obj (α : F ⟶ targetPresheaf) (f : T ⟶ S) :
    (F.map f.op).toFunctor ⋙ (α.app (op T)).toFunctor =
      (α.app (op S)).toFunctor ⋙ (targetPresheaf.map f.op).toFunctor :=
  congrArg Cat.Hom.toFunctor (α.naturality f.op)

set_option backward.isDefEq.respectTransparency false in
theorem cartesian_image (α : F ⟶ targetPresheaf) (f : T ⟶ S) (x : F.obj (op S)) :
    (totalMap α).map (cartesianLift (F := F.toPseudofunctor') x f) =
      homOver (F := targetPresheaf.toPseudofunctor') f (eqToHom (Functor.congr_obj (naturality_obj α f) x)) := by
  refine Hom.ext _ _ ?_ ?_
  · rfl
  erw [eqToHom_refl,Category.comp_id]
  change (α.app (op T)).toFunctor.map (𝟙 _) ≫ (eqToIso (α.naturality f.op)).hom.toNatTrans.app x =
    eqToHom (Functor.congr_obj (naturality_obj α f) x)
  rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact Cat.eqToHom_app _ _ (α.naturality f.op) x

set_option backward.isDefEq.respectTransparency false in
/-- The square relating pullback in the fibers to composition in the
total category, after applying a transformation. -/
theorem cartesian_square (α : F ⟶ targetPresheaf) (f : T ⟶ S)
    (t : (α.app (op S)).toFunctor.obj x ⟶ (α.app (op S)).toFunctor.obj y) :
    (totalMap α).map (cartesianLift (F := F.toPseudofunctor') x f) ≫ (fiberIn targetPresheaf S).map t =
      (fiberIn targetPresheaf T).map (along (targetPresheaf.map f.op).toFunctor (naturality_obj α f) t) ≫
        (totalMap α).map (cartesianLift (F := F.toPseudofunctor') y f) := by
  rw [cartesian_image,cartesian_image]
  let i := eqToHom (Functor.congr_obj (naturality_obj α f) x)
  erw [Binary.homOver_post (F := targetPresheaf.toPseudofunctor') f _ i t]
  change homOver (F := targetPresheaf.toPseudofunctor')
    (X := .mk T ((α.app (op T)).toFunctor.obj ((F.map f.op).toFunctor.obj x)))
    (Y := .mk S ((α.app (op S)).toFunctor.obj y)) f (i ≫ (targetPresheaf.map f.op).toFunctor.map t) = _
  rw [homOver_factor,homOver_factor,← Category.assoc]
  unfold fiberIn
  erw [← Functor.map_comp]
  simp [along,i]
  rfl

end Wormholes.Source.Split
