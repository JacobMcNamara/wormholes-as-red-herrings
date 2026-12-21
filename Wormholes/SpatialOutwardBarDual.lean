module

public import Wormholes.SpatialOutwardBar
public import Wormholes.SpatialPartialDuality

/-!
# Conjugation commutes with reversing the arrows of time

Reverse a bordism A ⟶ B to obtain B^∨ ⟶ A^∨. On the outgoing
boundary this interchanges the two summands and uses B^∨∨ = B.
Conjugating first gives the same maps because conjugation commutes
with duality.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Wormholes.Spatial.Boundary (paired map_sum pair_eqToHom swap)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
    (hermitianLaws : hermitianData.HermitianLaws)
  {A B : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar

theorem reverseMap_transport (A B : Boundary.{w} Component) :
    reverseMap hermitianData A B = swap B (hermitianData.dual A) ≫
      eqToHom (congrArg (Boundary.sum (hermitianData.dual A)) (hermitianData.dual_sq B).symm) := by
  rw [reverseMap, Boundary.HermitianData.eta, paired,
    show 𝟙 (hermitianData.dual A) = eqToHom (rfl : hermitianData.dual A = _) from rfl, pair_eqToHom]

private theorem swap_transport (J : Component ⥤ Component) (X Y : Boundary.{w} Component)
    {Y' V : Boundary.{w} Component}
    (h : (Boundary.map J).obj Y = Y') (l : (Boundary.map J).obj (Y.sum X) = V)
    (r : Y'.sum ((Boundary.map J).obj X) = V) :
    (Boundary.map J).map (swap X Y) ≫ eqToHom l =
      eqToHom ((map_sum J X Y).trans (congrArg (Boundary.sum ((Boundary.map J).obj X)) h)) ≫
        swap ((Boundary.map J).obj X) Y' ≫ eqToHom r := by
  cases h
  cases r
  rw [eqToHom_refl, Category.comp_id]
  exact Boundary.map_swap J X Y

private theorem dual_transport (h : A = B) :
    hermitianData.inverseDualIso (eqToHom h) = eqToHom (congrArg hermitianData.dual h) := by
  subst B
  exact dual_id hermitianData A

theorem barMap_reverse (A B : Boundary.{w} Component) :
    (conjugationFunctor).map (reverseMap hermitianData A B) ≫ barMap hermitianData hermitianLaws
      (hermitianData.dual B) (hermitianData.dual A) ≫
      paired (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A))
        (hermitianData.inverseDualIso (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm B))) =
    barMap hermitianData hermitianLaws A B ≫ reverseMap hermitianData ((conjugationFunctor).obj A)
      ((conjugationFunctor).obj B) := by
  rw [reverseMap_transport, reverseMap_transport, (conjugationFunctor).map_comp, eqToHom_map,
    barMap_transport, barMap_transport, dual_transport, paired, pair_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans]
  exact swap_transport hermitianData.bar B (hermitianData.dual A)
    (hermitianData.commute_at rfl hermitianLaws.comm A) _ _

variable (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))

theorem bar_reverse (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    change hermitianData (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm B))
      (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A))
      (bar hermitianData hermitianLaws regionConjugation (reverse hermitianData A B x)) =
    reverse hermitianData ((conjugationFunctor).obj A) ((conjugationFunctor).obj B)
      (bar hermitianData hermitianLaws regionConjugation x) := by
  rw [change, bar, bar, reverse, reverse, regionConjugation.conj_relabelBoundary, relabelBoundary_comp,
    relabelBoundary_comp, relabelBoundary_comp,
    barMap_reverse hermitianData hermitianLaws]

end Wormholes.Spatial.Germ.Outward
