module

public import Wormholes.SourceEnrichedStar

/-!
# Lifting a single arrow with varying target

The degree-zero isofibration first chooses the new object and lifts
one endpoint of the path of arrows. The fibration of the simplicial
hom space lifts the rest of that path with the object now fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite HomotopicalAlgebra Split
open scoped Simplicial SSet.modelCategoryQuillen

universe u v
variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}}

local notation "opZero" => op ⦋0⦌

/-- The algebraic hypotheses of the relative nerve theorem. -/
structure FibrantMap (η : P ⟶ Q) : Prop where
  source : ∀ n, Function.Bijective (constant P n).obj
  target : ∀ n, Function.Bijective (constant Q n).obj
  changes : ∀ x : P.obj opZero, Function.Surjective (Change.map (x := x) (η.app opZero))
  hom : ∀ x y, Fibration (mapVertical η x y)

variable {η : P ⟶ Q} (H : FibrantMap η)

local notation "componentFunctor" => Cat.Hom.toFunctor (η.app opZero)

theorem mapVertical_zero (η : P ⟶ Q) {x y : P.obj opZero} (a : x ⟶ y) :
    (mapVertical η x y).app opZero ((constant P opZero).map a) =
      (constant Q opZero).map ((η.app opZero).toFunctor.map a) := by
  have e := Functor.congr_hom (constant_map η opZero) a
  exact e.symm

private theorem lift_change {A B : Cat.{v,u}} {targetFunctor : A ⟶ B} (x : A)
    (h : Function.Surjective (Change.map (x := x) targetFunctor))
    (y : B) (b : targetFunctor.toFunctor.obj x ⟶ y) :
    ∃ z : A, targetFunctor.toFunctor.obj z = y ∧ ∃ a : x ⟶ z, HEq (targetFunctor.toFunctor.map a) b := by
  obtain ⟨⟨z,a⟩,hz⟩ := h ⟨y,b⟩
  have hl := Sigma.mk.inj hz
  exact ⟨z,hl.1,a,hl.2⟩

private theorem lift_path {X Y : SSet.{v}} (f : X ⟶ Y) (hf : Fibration f)
    (x : X _⦋0⦌) (y : Y _⦋1⦌) (e : f.app _ x = Y.δ 0 y) :
    ∃ z : X _⦋1⦌, f.app _ z = y := by
  obtain ⟨z,_,hz⟩ := (Horn.fills_iff f).mpr hf (n := 0) (k := 1) (fun _ _ => x) (by
    intro i hi j hj m a b h
    rw [Subsingleton.elim a b]) y (by
      intro i hi
      have : i = 0 := (by decide : ∀ j : Fin 2, j ≠ 1 → j = 0) i hi
      rw [this,e])
  exact ⟨z,hz⟩

include H in
theorem FibrantMap.lift_edge (x : P.obj opZero) (y : Q.obj opZero)
    (b : (vertical Q ((componentFunctor).obj x) y) _⦋1⦌) :
    ∃ z : P.obj opZero, (componentFunctor).obj z = y ∧
      ∃ a : (vertical P x z) _⦋1⦌, HEq ((mapVertical η x z).app _ a) b := by
  have : (constant Q opZero).Full := by rw [constant_zero]; infer_instance
  obtain ⟨u,hu⟩ := (constant Q opZero).map_surjective ((vertical Q ((componentFunctor).obj x) y).δ 0 b)
  obtain ⟨z,rfl,t,ht⟩ := lift_change x (H.changes x) y u
  obtain rfl := eq_of_heq ht
  obtain ⟨a,ha⟩ := lift_path (mapVertical η x z) (H.hom x z) ((constant P opZero).map t) b
    ((mapVertical_zero η t).trans hu)
  exact ⟨z,rfl,a,heq_of_eq ha⟩

end Wormholes.Source.Diagonal
