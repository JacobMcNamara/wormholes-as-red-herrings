module

public import Wormholes.SourceEnrichedNaturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Simplices of identifications over a fixed arrow

Start with a simplicial diagram of category-valued presheaves. At each
degree take the category of elements. For two objects in degree zero,
the arrows between their constant simplices over a given base map
form a simplicial set. This construction retains higher simplices and
the given base map throughout.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite
open scoped Simplicial

namespace Split

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {i : A ⥤ B} {j : A ⥤ C} {k : A ⥤ D} {X Y Z : A}

/-- Apply a functor to an arrow with specified endpoints. -/
def along (F : B ⥤ C) (h : j = i ⋙ F) (f : i.obj X ⟶ i.obj Y) : j.obj X ⟶ j.obj Y :=
  eqToHom (Functor.congr_obj h X) ≫ F.map f ≫ eqToHom (Functor.congr_obj h Y).symm

theorem along_id (F : B ⥤ B) (e : F = 𝟭 B) (h : i = i ⋙ F)
    (f : i.obj X ⟶ i.obj Y) : along F h f = f := by
  subst F
  simp [along]

theorem along_comp (F : B ⥤ C) (secondFunctor : C ⥤ D) (H : B ⥤ D) (e : H = F ⋙ secondFunctor)
    (h : j = i ⋙ F) (l : k = j ⋙ secondFunctor) (m : k = i ⋙ H)
    (f : i.obj X ⟶ i.obj Y) : along H m f = along secondFunctor l (along F h f) := by
  subst k j H
  simp [along]

theorem along_pre (F : B ⥤ C) (h : j = i ⋙ F) (g : Z ⟶ X) (f : i.obj X ⟶ i.obj Y) :
    along F h (i.map g ≫ f) = j.map g ≫ along F h f := by
  subst j
  simp [along]

end Split

universe u v u' v'

/-- A simplicial diagram of split groupoid-valued presheaves with
constant objects. The arrow simplicial sets may have higher homotopy. -/
structure EnrichedDiagram (C : Type u) [Category.{v} C] where
  value : SimplexCategoryᵒᵖ ⥤ Cᵒᵖ ⥤ Cat.{v',u'}
  [groupoids : ∀ n : SimplexCategoryᵒᵖ, ∀ X : C, IsGroupoid ((value.obj n).obj (op X))]
  objects : ∀ (n : SimplexCategoryᵒᵖ) (X : Cᵒᵖ),
    Function.Bijective
      (((value.map (SimplexCategory.isTerminalZero.op.to n)).app X).toFunctor.obj)

attribute [instance] EnrichedDiagram.groupoids

namespace EnrichedDiagram

open Split

variable {C : Type u} [Category.{v} C] (D : EnrichedDiagram.{u,v,u',v'} C)
  {m n p : SimplexCategoryᵒᵖ}

abbrev Total (n : SimplexCategoryᵒᵖ) := (D.value.obj n).toPseudofunctor'.CoGrothendieck

abbrev projection (n : SimplexCategoryᵒᵖ) :=
  Pseudofunctor.CoGrothendieck.forget (D.value.obj n).toPseudofunctor'

abbrev action (a : m ⟶ n) : D.Total m ⥤ D.Total n := totalMap (D.value.map a)

theorem action_id (n : SimplexCategoryᵒᵖ) : D.action (𝟙 n) = 𝟭 _ := by
  unfold action
  rw [D.value.map_id,totalMap_id]

theorem action_comp (a : m ⟶ n) (b : n ⟶ p) :
    D.action (a ≫ b) = D.action a ⋙ D.action b := by
  unfold action
  rw [D.value.map_comp,totalMap_comp]

abbrev constant (n : SimplexCategoryᵒᵖ) := D.action (SimplexCategory.isTerminalZero.op.to n)

theorem constant_zero : D.constant (op ⦋0⦌) = 𝟭 _ := by
  unfold constant
  rw [SimplexCategory.isTerminalZero.op.to_self,action_id]

theorem constant_action (a : m ⟶ n) : D.constant n = D.constant m ⋙ D.action a := by
  unfold constant
  rw [← action_comp,SimplexCategory.isTerminalZero.op.hom_ext
    (SimplexCategory.isTerminalZero.op.to m ≫ a) (SimplexCategory.isTerminalZero.op.to n)]

variable {X Y Z : D.Total (op ⦋0⦌)}

/-- A simplex in the space of arrows above `f`. -/
abbrev Simplex (f : X.base ⟶ Y.base) (n : SimplexCategoryᵒᵖ) :=
  {t : (D.constant n).obj X ⟶ (D.constant n).obj Y // t.base = f}

theorem along_base (a : m ⟶ n) (t : (D.constant m).obj X ⟶ (D.constant m).obj Y) :
    (along (D.action a) (D.constant_action a) t).base = t.base := by
  change (D.projection n).map (along (D.action a) (D.constant_action a) t) = t.base
  rw [along,Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map]
  change eqToHom (show X.base = X.base from rfl) ≫ t.base ≫
    eqToHom (show Y.base = Y.base from rfl) = t.base
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]

def changeSimplex {f : X.base ⟶ Y.base} (a : m ⟶ n) (t : D.Simplex f m) : D.Simplex f n :=
  ⟨along (D.action a) (D.constant_action a) t.val, (D.along_base a t.val).trans t.property⟩

/-- All degrees of the identification space over a fixed base map. -/
def identifications (f : X.base ⟶ Y.base) : SSet.{max v v'} where
  obj := D.Simplex f
  map a := ↾(D.changeSimplex a)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (along_id _ (D.action_id n) (D.constant_action (𝟙 n)) t.val)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (along_comp _ _ _ (D.action_comp a b)
      (D.constant_action a) (D.constant_action b) (D.constant_action (a ≫ b)) t.val)

end EnrichedDiagram
end Wormholes.Source
