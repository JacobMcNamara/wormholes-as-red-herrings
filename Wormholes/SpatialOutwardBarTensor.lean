module

public import Wormholes.SpatialOutwardMiddle
public import Wormholes.SpatialOutwardBar
public import Wormholes.SpatialOutwardConjugateUnion

/-!
# Conjugation preserves disjoint union of bordisms

The isomorphism from the conjugate of a disjoint union to the
disjoint union of the conjugates respects the incoming and outgoing
identifications after using (3.10).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

open Boundary (pair_eqToHom)

local notation "κ" => hermitianData.commute_at rfl hermitianLaws.comm

private theorem split_before (A B X Y : Boundary.{w} Component) :
    eqToHom (map_sum hermitianData.bar (B.sum (hermitianData.dual A)) (Y.sum (hermitianData.dual X))) ≫
      paired (barMap hermitianData hermitianLaws A B) (barMap hermitianData hermitianLaws X Y) =
    splitFour hermitianData.bar B (hermitianData.dual A) Y (hermitianData.dual X) ≫
      paired (paired (𝟙 (conjugateBoundary B)) (eqToHom (κ A))) (paired (𝟙 (conjugateBoundary Y))
        (eqToHom (κ X))) := by
  unfold splitFour barMap
  rw [Category.assoc, pair_comp]

private theorem split_after (A B X Y : Boundary.{w} Component) :
    (conjugationFunctor).map (paired (𝟙 (B.sum Y)) (eqToHom (map_sum hermitianData.reverseArrowOfTime A
      X).symm)) ≫
        barMap hermitianData hermitianLaws (A.sum X) (B.sum Y) =
      splitFour hermitianData.bar B Y (hermitianData.dual A) (hermitianData.dual X) ≫
        paired (paired (𝟙 (conjugateBoundary B)) (𝟙 (conjugateBoundary Y))) (paired (eqToHom (κ A))
          (eqToHom (κ X))) ≫
        paired (𝟙 ((conjugateBoundary B).sum (conjugateBoundary Y)))
          (eqToHom (map_sum hermitianData.reverseArrowOfTime (conjugateBoundary A) (conjugateBoundary X)).symm) ≫
        paired (eqToHom (map_sum hermitianData.bar B Y).symm)
          (hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.bar A X).symm)) := by
  have hid (P : Boundary.{w} Component) : 𝟙 P = eqToHom (rfl : P = P) := rfl
  rw [barMap_transport]
  unfold splitFour paired Boundary.HermitianData.inverseDualIso
  simp only [hid, pair_eqToHom, eqToHom_map, eqToHom_trans]
  erw [pair_eqToHom, pair_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rfl

theorem bar_shuffle (A B X Y : Boundary.{w} Component) :
    (conjugationFunctor).map (shuffle hermitianData A B X Y) ≫ barMap hermitianData hermitianLaws (A.sum X)
      (B.sum Y) =
      eqToHom (map_sum hermitianData.bar (B.sum (hermitianData.dual A)) (Y.sum (hermitianData.dual X))) ≫
        paired (barMap hermitianData hermitianLaws A B) (barMap hermitianData hermitianLaws X Y) ≫
        shuffle hermitianData (conjugateBoundary A) (conjugateBoundary B) (conjugateBoundary X)
          (conjugateBoundary Y) ≫
        paired (eqToHom (map_sum hermitianData.bar B Y).symm)
          (hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.bar A X).symm)) := by
  unfold shuffle
  have hm := map_swapMiddle hermitianData.bar B (hermitianData.dual A) Y (hermitianData.dual X)
  have hn := swapMiddle_natural (𝟙 (conjugateBoundary B)) (eqToHom (κ A)) (𝟙 (conjugateBoundary Y))
    (eqToHom (κ X))
  erw [Functor.map_comp, Category.assoc, split_after hermitianData hermitianLaws A B X Y, ← Category.assoc]
  erw [hm]
  rw [← Category.assoc (eqToHom _), split_before hermitianData hermitianLaws]
  simp only [Category.assoc]
  rw [← Category.assoc (paired (paired (𝟙 (conjugateBoundary B)) (eqToHom (κ A)))
    (paired (𝟙 (conjugateBoundary Y)) (eqToHom (κ X)))), hn, Category.assoc]
  rfl

theorem bar_tensor (unionData : Union boundaryFunctor) (hm : ConjugationDisjointUnion hermitianData.bar
    regionConjugation unionData)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData
      X Y) :
    bar hermitianData hermitianLaws regionConjugation (unionData.tensor hermitianData x y) =
      change hermitianData (eqToHom (map_sum hermitianData.bar A X).symm)
        (eqToHom (map_sum hermitianData.bar B Y).symm)
        (unionData.tensor hermitianData (bar hermitianData hermitianLaws regionConjugation x)
          (bar hermitianData hermitianLaws regionConjugation y)) := by
  rw [bar, Union.tensor, regionConjugation.conj_relabelBoundary, Union.tensor, bar, bar,
    unionData.pair_relabelBoundary,
    ← conj_pair hermitianData.bar regionConjugation unionData hm, change]
  simp only [relabelBoundary_comp, Category.assoc]
  exact congrArg (fun k => relabelBoundary k (regionConjugation.conj (unionData.pair x y)))
    (bar_shuffle hermitianData hermitianLaws A B X Y)

theorem bar_tensor_heq (unionData : Union boundaryFunctor) (hm : ConjugationDisjointUnion hermitianData.bar
    regionConjugation unionData)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData
      X Y) :
    HEq (unionData.tensor hermitianData (bar hermitianData hermitianLaws regionConjugation x)
      (bar hermitianData hermitianLaws regionConjugation y)) (bar hermitianData hermitianLaws regionConjugation
      (unionData.tensor hermitianData x y)) := by
  rw [bar_tensor hermitianData hermitianLaws regionConjugation unionData hm]
  exact (change_heq hermitianData _ _ _).symm

end Wormholes.Spatial.Germ.Outward
