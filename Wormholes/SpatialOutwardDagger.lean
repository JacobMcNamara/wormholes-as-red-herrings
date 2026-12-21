module

public import Wormholes.SpatialOutwardBar
public import Wormholes.SpatialKetBordism
public import Wormholes.SpatialOutwardDaggerMap

/-!
# The dagger N† : B ⟶ A of N : A ⟶ B

Conjugate the region and use `daggerMap` to identify the outgoing
boundary with A ⊔ B^∨ as prescribed by (3.17). The cancellation
identities for ρ imply N†† = N.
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
local notation "ρ" => hermitianData.rhoAt rfl
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

theorem dual_inverse (u : A ⟶ U) :
    hermitianData.inverseDualIso (Groupoid.inv u) = Groupoid.inv (hermitianData.inverseDualIso u) := by
  apply (cancel_mono (hermitianData.inverseDualIso u)).mp
  rw [← dual_comp, Groupoid.inv_comp, Groupoid.inv_comp, dual_id]

theorem rho_inverse_natural (u : A ⟶ U) :
    hermitianData.inverseDualIso ((conjugationFunctor).map u) ≫ Groupoid.inv (ρ U) = Groupoid.inv (ρ A) ≫ u := by
  have hr : u ≫ ρ U = ρ A ≫ hermitianData.inverseDualIso ((conjugationFunctor).map u) := by
    rw [rho_family, rho_family]
    exact Boundary.rhoFamily_natural hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho u
  apply (cancel_epi (ρ A)).mp
  rw [← Category.assoc, ← hr, Category.assoc, Groupoid.comp_inv, Category.comp_id,
    ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

def dagger (x : BordismIsoClass boundaryFunctor hermitianData A B) : BordismIsoClass boundaryFunctor
    hermitianData B A :=
  change hermitianData (Groupoid.inv (ρ B)) (Groupoid.inv (ρ A))
    (reverse hermitianData (conjugateBoundary A) (conjugateBoundary B)
      (bar hermitianData hermitianLaws regionConjugation x))

theorem dagger_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation (change hermitianData u v x) =
      change hermitianData v u (dagger hermitianData hermitianLaws regionConjugation x) := by
  rw [dagger, dagger, bar_change, reverse_change, change_comp, change_comp,
    rho_inverse_natural, rho_inverse_natural]

theorem dagger_chart (A B : Boundary.{w} Component) :
    barMap hermitianData hermitianLaws A B ≫ reverseMap hermitianData (conjugateBoundary A)
      (conjugateBoundary B) ≫
        paired (Groupoid.inv (ρ A)) (hermitianData.inverseDualIso (Groupoid.inv (ρ B))) =
      daggerMap hermitianData hermitianLaws A B := by
  rw [barMap, reverseMap, daggerMap, Category.assoc, Category.assoc,
    ← Category.assoc (paired _ _), swap_trans]
  erw [Category.assoc, ← Category.assoc (paired _ _), pair_comp, pair_trans, Category.comp_id,
    Category.id_comp, dual_inverse, rho_family, rho_family]
  rfl

theorem dagger_eq (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation x = relabelBoundary (daggerMap hermitianData
      hermitianLaws A B) (regionConjugation.conj x) := by
  rw [dagger, change, reverse, bar, relabelBoundary_comp, relabelBoundary_comp, dagger_chart]

theorem dagger_involutive (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws regionConjugation
      x) = x := by
  rw [dagger_eq, dagger_eq, regionConjugation.conj_relabelBoundary, regionConjugation.conj_conj,
    relabelBoundary_comp, relabelBoundary_comp,
    daggerMap_square, eqToHom_trans, eqToHom_refl, relabelBoundary_id]

theorem incoming_via_dagger (u : A ⟶ U) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation (relabelOutgoing hermitianData u
      (dagger hermitianData hermitianLaws regionConjugation x)) = relabelIncoming hermitianData u x := by
  rw [outgoing_as_change, dagger_change, dagger_involutive, incoming_as_change]

end Wormholes.Spatial.Germ.Outward
