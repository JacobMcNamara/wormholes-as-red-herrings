module

public import Wormholes.BUDetermineMate
public import Wormholes.FullSubcategoryPairing

/-!
# Determining mates in a full monoidal subcategory

An ambient calculation with the underlying coevaluations suffices to identify a
mate in the subcategory. The faithful inclusion reflects the slide, so
the chosen dual structures need only be unfolded to identify the coevaluations.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] {X Y : P.FullSubcategory}

/-- An ambient right coevaluation identity determines the right mate in the subcategory. -/
theorem fullRightAdjointMate_of_coev_slide [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) (g : Yᘁ ⟶ Xᘁ)
    (c : 𝟙_ C ⟶ X.obj ⊗ (Xᘁ).obj) (c' : 𝟙_ C ⟶ Y.obj ⊗ (Yᘁ).obj)
    (hc : (η_ X (Xᘁ)).hom = c) (hc' : (η_ Y (Yᘁ)).hom = c')
    (h : c ≫ (f.hom ⊗ₘ 𝟙 (Xᘁ).obj) = c' ≫ (𝟙 Y.obj ⊗ₘ g.hom)) :
    rightAdjointMate f = g := by
  rw [← hc, ← hc'] at h
  apply rightAdjointMate_of_coev_slide f g
  exact P.ι.map_injective h

/-- An ambient left coevaluation identity determines the left mate in the subcategory. -/
theorem fullLeftAdjointMate_of_coev_slide [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) (g : (ᘁY : P.FullSubcategory) ⟶ (ᘁX : P.FullSubcategory))
    (c : 𝟙_ C ⟶ (ᘁX).obj ⊗ X.obj) (c' : 𝟙_ C ⟶ (ᘁY).obj ⊗ Y.obj)
    (hc : (η_ (ᘁX) X).hom = c) (hc' : (η_ (ᘁY) Y).hom = c')
    (h : c ≫ (𝟙 (ᘁX).obj ⊗ₘ f.hom) = c' ≫ (g.hom ⊗ₘ 𝟙 Y.obj)) :
    leftAdjointMate f = g := by
  rw [← hc, ← hc'] at h
  apply leftAdjointMate_of_coev_slide f g
  exact P.ι.map_injective h

end Wormholes
