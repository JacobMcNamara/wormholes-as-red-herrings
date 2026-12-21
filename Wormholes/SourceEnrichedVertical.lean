module

public import Wormholes.SourceEnrichedSimplices
public import Wormholes.SourceEnrichedHorn

/-!
# Spaces of vertical arrows in a simplicial groupoid

These are the actual simplicial hom spaces between two fixed objects.
The constant-object maps need not be definitionally the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite Split
open scoped Simplicial

universe u v

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}} {m n : SimplexCategoryᵒᵖ}

local notation "opZero" => op ⦋0⦌

abbrev constant (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) (n : SimplexCategoryᵒᵖ) :
    P.obj opZero ⥤ P.obj n := (P.map (SimplexCategory.isTerminalZero.op.to n)).toFunctor

theorem constant_zero (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) : constant P opZero = 𝟭 _ := by
  unfold constant
  rw [SimplexCategory.isTerminalZero.op.to_self,P.map_id]
  rfl

theorem constant_action (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) (a : m ⟶ n) :
    constant P n = constant P m ⋙ (P.map a).toFunctor := by
  have e : P.map (SimplexCategory.isTerminalZero.op.to n) =
      P.map (SimplexCategory.isTerminalZero.op.to m) ≫ P.map a := by
    rw [← P.map_comp,SimplexCategory.isTerminalZero.op.hom_ext
      (SimplexCategory.isTerminalZero.op.to m ≫ a) (SimplexCategory.isTerminalZero.op.to n)]
  exact congrArg Cat.Hom.toFunctor e

theorem constant_map (η : P ⟶ Q) (n : SimplexCategoryᵒᵖ) :
    (η.app opZero).toFunctor ⋙ constant Q n = constant P n ⋙ (η.app n).toFunctor :=
  congrArg Cat.Hom.toFunctor (η.naturality (SimplexCategory.isTerminalZero.op.to n)).symm

/-- The hom space between two objects of a simplicial groupoid. -/
def vertical (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) (x y : P.obj opZero) : SSet.{v} where
  obj n := (constant P n).obj x ⟶ (constant P n).obj y
  map a := ↾(along (X := x) (Y := y) (P.map a).toFunctor (constant_action P a))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro t
    exact along_id _ (congrArg Cat.Hom.toFunctor (P.map_id n)) (constant_action P (𝟙 n)) t
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro t
    exact along_comp _ _ _ (congrArg Cat.Hom.toFunctor (P.map_comp a b))
      (constant_action P a) (constant_action P b) (constant_action P (a ≫ b)) t

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial functor acts on each hom space. -/
def mapVertical (η : P ⟶ Q) (x y : P.obj opZero) :
    vertical P x y ⟶ vertical Q ((η.app opZero).toFunctor.obj x) ((η.app opZero).toFunctor.obj y) where
  app n := ↾(along (X := x) (Y := y) (η.app n).toFunctor (constant_map η n))
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro t
    have eq := Functor.congr_hom (congrArg Cat.Hom.toFunctor (η.naturality a))
      (show (constant P m).obj x ⟶ (constant P m).obj y from t)
    change (η.app n).toFunctor.map ((P.map a).toFunctor.map _) = _ at eq
    change along _ (constant_map η n) (along _ (constant_action P a) t) =
      along (X := (η.app opZero).toFunctor.obj x) (Y := (η.app opZero).toFunctor.obj y) _
        (constant_action Q a) (along (X := x) (Y := y) _ (constant_map η m) t)
    simp only [along,Functor.map_comp,eqToHom_map,eq,Category.assoc,
      eqToHom_trans_assoc,eqToHom_trans]
    rfl

theorem mapVertical_id (η : P ⟶ Q) (x : P.obj opZero) (n : SimplexCategoryᵒᵖ) :
    (mapVertical η x x).app n (𝟙 ((constant P n).obj x)) =
      𝟙 ((constant Q n).obj ((η.app opZero).toFunctor.obj x)) := by
  change along _ (constant_map η n) _ = _
  simp [along]

theorem vertical_id (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) (x : P.obj opZero) (a : m ⟶ n) :
    (vertical P x x).map a (𝟙 ((constant P m).obj x)) = 𝟙 ((constant P n).obj x) := by
  change along _ (constant_action P a) _ = _
  simp [along]

end Wormholes.Source.Diagonal
