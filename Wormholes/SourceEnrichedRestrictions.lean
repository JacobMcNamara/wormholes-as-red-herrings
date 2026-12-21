module

public import Wormholes.SourceEnrichedSimplices
public import Wormholes.SourceHigherLifts

/-!
# Restricting simplicial families of identifications

Use the constant simplex at a morphism of the total category to
precompose an identification over a fixed base map. This operation
commutes with faces and degeneracies. The vertices are exactly
the lifts of the given base map, before quotienting by homotopy.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.EnrichedDiagram

open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v u' v'
variable {C : Type u} [Category.{v} C] (D : EnrichedDiagram.{u,v,u',v'} C)

local notation "opZero" => op ⦋0⦌

variable {X Y Z : D.Total opZero}

/-- Precomposition by a morphism of the total category, viewed as a constant simplex. -/
def restrict (g : X ⟶ Y) {f : Y.base ⟶ Z.base} {p : X.base ⟶ Z.base}
    (h : g.base ≫ f = p) : D.identifications f ⟶ D.identifications p where
  app n := ↾fun t => ⟨(D.constant n).map g ≫ t.val, by
    change g.base ≫ t.val.base = p
    erw [t.property,h]⟩
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (Split.along_pre (D.action a) (D.constant_action a) g t.val).symm

/-- Fix the target and retain the base arrow in the index category. -/
def spaces (Z : D.Total opZero) :
    (CostructuredArrow (D.projection opZero) Z.base)ᵒᵖ ⥤ SSet.{max v v'} where
  obj a := D.identifications (X := a.unop.left) (Y := Z) a.unop.hom
  map a := D.restrict (Z := Z) a.unop.left (CostructuredArrow.w a.unop)
  map_id a := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (by
      change (D.constant n).map (𝟙 _) ≫ t.val = t.val
      erw [(D.constant n).map_id,Category.id_comp])
  map_comp a b := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (by
      change (D.constant n).map (b.unop.left ≫ a.unop.left) ≫ t.val =
        (D.constant n).map b.unop.left ≫ (D.constant n).map a.unop.left ≫ t.val
      rw [Functor.map_comp,Category.assoc])

/-- The degree-zero comparison of actual lifts with vertices. -/
def vertices (f : X.base ⟶ Y.base) :
    {t : X ⟶ Y // t.base = f} ≃ (D.identifications f) _⦋0⦌ :=
  Equiv.ofBijective (fun t => ⟨(D.constant opZero).map t.val,t.property⟩) (by
    have : (D.constant opZero).Full := by rw [D.constant_zero]; infer_instance
    have : (D.constant opZero).Faithful := by rw [D.constant_zero]; infer_instance
    constructor
    · intro a b h
      exact Subtype.ext ((D.constant opZero).map_injective (congrArg Subtype.val h))
    · intro t
      obtain ⟨g,hg⟩ := (D.constant opZero).map_surjective t.val
      have h : g.base = f := (congrArg Pseudofunctor.CoGrothendieck.Hom.base hg).trans t.property
      exact ⟨⟨g,h⟩,Subtype.ext hg⟩)

/-- Restriction of the space of identifications along a monomorphism of
the base is a Kan fibration. -/
def Fibrant : Prop :=
  ∀ {X Y Z : D.Total opZero} (g : X ⟶ Y) (f : Y.base ⟶ Z.base),
    Mono g.base → Fibration (D.restrict (Z := Z) (f := f) g rfl)

/-- The simplicial lifts are derived from the single diagram of groupoids. -/
def lifts (h : D.Fibrant) (hk : ∀ {X Y : D.Total opZero} (f : X.base ⟶ Y.base),
    (D.identifications f).KanComplex) : SimplicialLifts (D.projection opZero) where
  space := D.spaces
  kan _ _ := hk _
  vertex _ _ := D.vertices _
  natural Y _ _ i t :=
    Subtype.ext ((D.constant opZero).map_comp i.left t.val).symm
  fibrant Y a b i hi := by
    have e : i.left.base ≫ b.hom = a.hom := CostructuredArrow.w i
    change Fibration (D.restrict (Z := Y) (f := b.hom) i.left e)
    generalize a.hom = p at e ⊢
    subst p
    exact h _ _ hi

end Wormholes.Source.EnrichedDiagram
