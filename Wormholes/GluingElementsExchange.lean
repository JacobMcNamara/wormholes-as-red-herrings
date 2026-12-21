module

public import Wormholes.GluingElementsComposition
public import Wormholes.SpatialOutwardBarTensor

/-!
# Conjugating the exchange of outgoing components

The permutation used to express gluing as a single contraction
commutes with applying a functor to the components and with
independent changes of their four boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

namespace GluingDiagram

open Boundary (pair_comp swap map_sum)

theorem exchangeOutputs_natural {A' B' X' Y' : Boundary.{w} Component}
    (f : A ⟶ A') (g : B ⟶ B') (p : X ⟶ X') (q : Y ⟶ Y') :
    paired (paired f g) (paired p q) ≫ exchangeOutputs A' B' X' Y' =
      exchangeOutputs A B X Y ≫ paired (paired p g) (paired f q) := by
  unfold exchangeOutputs
  rw [← Category.assoc, swapMiddle_natural, Category.assoc, ← Category.assoc (paired _ _),
    pair_comp, Boundary.swap_trans, Category.comp_id]
  rw [Category.assoc, Category.assoc, ← swapMiddle_natural,
    ← Category.assoc (paired (swap _ _) _), pair_comp, Category.id_comp]

variable (J : Component ⥤ Component)

local notation "boundaryFunctor" => Boundary.map J
local notation "j" => Functor.obj (Boundary.map J)

private theorem map_firstSwap (A B X Y : Boundary.{w} Component) :
    (boundaryFunctor).map (paired (swap A B) (𝟙 (X.sum Y))) ≫ splitFour J B A X Y =
      splitFour J A B X Y ≫ paired (swap (j A) (j B)) (𝟙 ((j X).sum (j Y))) := by
  have h : (boundaryFunctor).map (paired (swap A B) (𝟙 (X.sum Y))) ≫
      eqToHom (map_sum J (B.sum A) (X.sum Y)) =
    eqToHom (map_sum J (A.sum B) (X.sum Y)) ≫
      paired ((boundaryFunctor).map (swap A B)) ((boundaryFunctor).map (𝟙 (X.sum Y))) :=
    Boundary.map_pair J _ _
  unfold splitFour
  rw [← Category.assoc, h, Category.assoc, Category.assoc, pair_comp, pair_comp,
    Boundary.map_swap, (boundaryFunctor).map_id, Category.id_comp, Category.comp_id]

theorem map_exchangeOutputs (A B X Y : Boundary.{w} Component) :
    (boundaryFunctor).map (exchangeOutputs A B X Y) ≫ splitFour J X B A Y =
      splitFour J A B X Y ≫ exchangeOutputs (j A) (j B) (j X) (j Y) := by
  unfold exchangeOutputs
  rw [(boundaryFunctor).map_comp, (boundaryFunctor).map_comp, Category.assoc, Category.assoc, map_swapMiddle,
    ← Category.assoc ((boundaryFunctor).map (paired _ _)), map_firstSwap, Category.assoc, ← Category.assoc,
    map_swapMiddle, Category.assoc]

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable (hermitianLaws : hermitianData.HermitianLaws)

/-- Conjugate the remaining boundary and the two components to be glued. -/
def conjugateBoundaryBeforeGluing (A U : Boundary.{w} Component) :
    conjugateBoundary (BoundaryBeforeGluing hermitianData A U) ⟶ BoundaryBeforeGluing hermitianData
      (conjugateBoundary A) (conjugateBoundary U) :=
  eqToHom (map_sum hermitianData.bar A (U.sum (hermitianData.dual U))) ≫ paired (𝟙 _)
    (barMap hermitianData hermitianLaws U U)

theorem conjugateBoundaryBeforeGluing_blocks (A B X : Boundary.{w} Component) :
    conjugateBoundaryBeforeGluing hermitianLaws (X.sum (hermitianData.dual A)) B ≫ blocks hermitianData
      (barMap hermitianData hermitianLaws A X) (𝟙 (conjugateBoundary B)) =
      eqToHom (map_sum hermitianData.bar (X.sum (hermitianData.dual A)) (B.sum (hermitianData.dual B))) ≫
        paired (barMap hermitianData hermitianLaws A X) (barMap hermitianData hermitianLaws B B) := by
  have h : hermitianData.inverseDualIso (𝟙 (conjugateBoundary B)) = 𝟙 (hermitianData.dual (conjugateBoundary
    B)) := (Boundary.map hermitianData.reverseArrowOfTime).map_id _
  have hid : paired (𝟙 (conjugateBoundary B)) (𝟙 (hermitianData.dual (conjugateBoundary B))) = 𝟙 _ :=
    Boundary.pair_id _ _
  rw [conjugateBoundaryBeforeGluing, blocks, h, hid, Category.assoc, pair_comp, Category.id_comp,
    Category.comp_id]

theorem exchangeOutputs_bar (A B X : Boundary.{w} Component) :
    (Boundary.map hermitianData.bar).map (exchangeOutputs B (hermitianData.dual A) X (hermitianData.dual B)) ≫
      conjugateBoundaryBeforeGluing hermitianLaws (X.sum (hermitianData.dual A)) B ≫ blocks hermitianData
        (barMap hermitianData hermitianLaws A X) (𝟙 (conjugateBoundary B)) =
    eqToHom (map_sum hermitianData.bar (B.sum (hermitianData.dual A)) (X.sum (hermitianData.dual B))) ≫
      paired (barMap hermitianData hermitianLaws A B) (barMap hermitianData hermitianLaws B X) ≫
      exchangeOutputs (conjugateBoundary B) (hermitianData.dual (conjugateBoundary A)) (conjugateBoundary X)
        (hermitianData.dual (conjugateBoundary B)) := by
  have split (U V : Boundary.{w} Component) :
      eqToHom (map_sum hermitianData.bar (U.sum (hermitianData.dual A)) (V.sum (hermitianData.dual B))) ≫
          paired (barMap hermitianData hermitianLaws A U) (barMap hermitianData hermitianLaws B V) =
        splitFour hermitianData.bar U (hermitianData.dual A) V (hermitianData.dual B) ≫
          paired (paired (𝟙 (conjugateBoundary U)) (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A)))
            (paired (𝟙 (conjugateBoundary V)) (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm
              B))) := by
    unfold splitFour barMap
    rw [Category.assoc, pair_comp]
  rw [conjugateBoundaryBeforeGluing_blocks, split, ← Category.assoc, map_exchangeOutputs,
    ← Category.assoc (eqToHom _), split, Category.assoc, Category.assoc,
    exchangeOutputs_natural]

end GluingDiagram


end Wormholes.Spatial.Germ.Outward
