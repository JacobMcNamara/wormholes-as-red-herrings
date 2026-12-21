module

public import WStar.Presentation
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Opposites of categories with specified preduals

The opposite hom space carries the original norm and predual.
Precomposition interchanges with postcomposition. In a dagger category
this realizes the conjugate category by sending an arrow to the opposite
of its dagger.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

universe v
variable {C : Type*} [Category.{v} C]

namespace OppositeCategory

scoped instance [DaggerCategory C] : DaggerCategory Cᵒᵖ where
  dagger f := (dagger f.unop).op
  dagger_id X := Quiver.Hom.unop_inj (dagger_id X.unop)
  dagger_comp f g := Quiver.Hom.unop_inj (dagger_comp g.unop f.unop)
  dagger_dagger f := Quiver.Hom.unop_inj (dagger_dagger f.unop)

theorem dagger_op [DaggerCategory C] {X Y : C} (f : X ⟶ Y) :
    dagger f.op = (dagger f).op := rfl

scoped instance [Preadditive C] [DaggerCategory C] [DaggerPreadditive C] :
    DaggerPreadditive Cᵒᵖ where
  dagger_add f g := Quiver.Hom.unop_inj (dagger_add f.unop g.unop)

scoped instance [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    [DaggerLinear ℂ C] : DaggerLinear ℂ Cᵒᵖ where
  dagger_smul c f := Quiver.Hom.unop_inj (dagger_smul c f.unop)

scoped instance [∀ X Y : C, Norm (X ⟶ Y)] (X Y : Cᵒᵖ) : Norm (X ⟶ Y) where
  norm f := ‖f.unop‖

end OppositeCategory

open scoped OppositeCategory

namespace Presentation

variable [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] (preduals : Presentation C)

/-- Opposite hom spaces identified by unop. -/
def unopLinear (X Y : Cᵒᵖ) : (X ⟶ Y) ≃ₗ[ℂ] (Y.unop ⟶ X.unop) where
  toFun f := f.unop
  invFun f := f.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oppositeHom (X Y : Cᵒᵖ) : Duality.{v} (X ⟶ Y) where
  pre := (preduals.hom Y.unop X.unop).pre
  eval := (unopLinear X Y).trans (preduals.hom Y.unop X.unop).eval
  norm_eval f := (preduals.hom Y.unop X.unop).norm_eval f.unop

def opposite : Presentation Cᵒᵖ where
  hom := preduals.oppositeHom
  precomp {_X _Y Z} f := preduals.postcomp (X := Z.unop) f.unop
  postcomp {X _Y _Z} g := preduals.precomp (Z := X.unop) g.unop

end Presentation
end WStar
