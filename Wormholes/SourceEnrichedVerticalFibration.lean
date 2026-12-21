module

public import Wormholes.SourceEnrichedFiber
public import Wormholes.SourceEnrichedNerveFibration

/-!
# Vertical Kan fibrations from fibrancy of spaces of lifts

Fix two objects over one base. Their vertical simplicial hom space
identifies with the space of lifts over the base identity. Restricting
the vertical arrows along a map of bases then amounts to precomposition
by a Cartesian arrow, after identifying the target by postcomposition
by a second Cartesian arrow. This proves the vertical part of the
hypothesis of the relative nerve theorem.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.EnrichedDiagram

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck HomotopicalAlgebra Split
open scoped Simplicial SSet.modelCategoryQuillen

universe u v u' v'

variable {C : Type u} [Category.{v} C] (D : EnrichedDiagram.{u,v,u',v'} C)
  {S T : C}

local notation "opZero" => op ⦋0⦌
local notation "vertices" => D.value.obj opZero
local notation "I" M:arg => fiberIn (vertices) M

abbrev sectionsOn (S : C) := D.value.flip.obj (op S)

abbrev onSections (f : T ⟶ S) : D.sectionsOn S ⟶ D.sectionsOn T := D.value.flip.map f.op

variable (x y : (D.value.obj opZero).obj (op S))

def verticalEquiv (n : SimplexCategoryᵒᵖ) :
    (Diagonal.vertical (D.sectionsOn S) x y).obj n ≃
      (D.identifications (X := (I S).obj x) (Y := (I S).obj y) (𝟙 S)).obj n :=
  fiberEquiv (D.value.obj n) ((Diagonal.constant (D.sectionsOn S) n).obj x)
    ((Diagonal.constant (D.sectionsOn S) n).obj y)

set_option backward.isDefEq.respectTransparency false in
theorem verticalEquiv_natural {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (t) :
    D.verticalEquiv x y n ((Diagonal.vertical (D.sectionsOn S) x y).map a t) =
      (D.identifications (X := (I S).obj x) (Y := (I S).obj y) (𝟙 S)).map a
        (D.verticalEquiv x y m t) := by
  apply Subtype.ext
  change (fiberIn (D.value.obj n) S).map
      (along _ (Diagonal.constant_action (D.sectionsOn S) a) t) =
    along (X := (I S).obj x) (Y := (I S).obj y) _ (D.constant_action a) ((fiberIn (D.value.obj m) S).map t)
  simp only [along,Functor.map_comp,eqToHom_map]
  erw [← fiberIn_natural (D.value.map a) (S := S) t]

private theorem restrict_fibration (hD : D.Fibrant) {X Y Z : D.Total opZero} (g : X ⟶ Y)
    {f : Y.base ⟶ Z.base} {p : X.base ⟶ Z.base} (e : g.base ≫ f = p) (hm : Mono g.base) :
    Fibration (D.restrict (Z := Z) (f := f) g e) := by
  subst p
  exact hD g f hm

set_option backward.isDefEq.respectTransparency false in
theorem vertical_fibration (hD : D.Fibrant) (f : T ⟶ S) [Mono f] :
    Fibration (Diagonal.mapVertical (D.onSections f) x y) := by
  let X := (I S).obj x
  let Y := (I S).obj y
  let z := ((vertices).map f.op).toFunctor.obj x
  let w := ((vertices).map f.op).toFunctor.obj y
  let g : (I T).obj z ⟶ X := cartesianLift (F := (vertices).toPseudofunctor') x f
  let j : (I T).obj w ⟶ Y := cartesianLift (F := (vertices).toPseudofunctor') y f
  have e : g.base ≫ 𝟙 S = 𝟙 T ≫ j.base := (Category.comp_id f).trans (Category.id_comp f).symm
  let r := D.restrict (Z := Y) (f := 𝟙 S) g e
  let l := D.post (X := (I T).obj z) (Y := (I T).obj w) (Z := Y) (𝟙 T) j
  have : Fibration r := D.restrict_fibration hD g e (show Mono f from inferInstance)
  have : IsIso l := D.post_isIso _ _
  refine Horn.fibration_of_comparison _ r (D.verticalEquiv x y)
    (fun n a => l.app n (D.verticalEquiv z w n a)) ?_ (fun a => D.verticalEquiv_natural x y a) ?_ ?_
  · intro n
    exact ((isIso_iff_bijective (l.app n)).mp inferInstance).injective.comp (D.verticalEquiv z w n).injective
  · intro m n a t
    erw [D.verticalEquiv_natural z w a t]
    exact ConcreteCategory.congr_hom (l.naturality a) _
  · intro n t
    apply Subtype.ext
    exact (cartesian_square (D.value.map (SimplexCategory.isTerminalZero.op.to n))
      f (x := x) (y := y) t).symm

theorem classifying_fibration (hD : D.Fibrant) (f : T ⟶ S) [Mono f]
    (h : Change.LiftsChanges (D.value.obj opZero) f) :
    Fibration (D.classifying.map f.op) := by
  have hs : ∀ n, IsGroupoid ((D.sectionsOn S).obj n) := fun n => D.groupoids n S
  have ht : ∀ n, IsGroupoid ((D.sectionsOn T).obj n) := fun n => D.groupoids n T
  apply Diagonal.FibrantMap.fibration (η := D.onSections f)
  exact ⟨fun n => D.objects n _,fun n => D.objects n _,h,
    fun x y => D.vertical_fibration x y hD f⟩

end Wormholes.Source.EnrichedDiagram
