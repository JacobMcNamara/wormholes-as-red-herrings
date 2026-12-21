module

public import Wormholes.SpatialContractionBordisms
public import Wormholes.SpatialOutwardReverseThree
public import Wormholes.SpatialOutwardMiddleUnit

/-!
# Invariance of the contraction identity under unitary isomorphisms

Both expressions transform in the same way by naturality of ρ
and of the reversal of the three outgoing components.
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
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
local notation "emptyBoundary" => Boundary.empty Component

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)

theorem unit_change (u : A ⟶ B) (a : BordismIsoClass boundaryFunctor hermitianData A A) :
    relabelOutgoing hermitianData (Boundary.unitL B) (change hermitianData u u a) =
      change hermitianData u (paired (𝟙 (emptyBoundary)) u) (relabelOutgoing hermitianData (Boundary.unitL
        A) a) := by
  rw [outgoing_as_change, outgoing_as_change, change_comp, change_comp,
    Category.id_comp, Category.comp_id, unitL_natural]

theorem inserted_change (u : A ⟶ B) (f a : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.inserted (change hermitianData u u f) (change hermitianData u u a) =
      change hermitianData u (paired (paired u ((conjugationFunctor).map u)) u) (gluing.inserted f a) := by
  rw [inserted, inserted, ketBordism_change, outgoing_as_change, unionData.tensor_change, unit_change,
    gluing.compose_change]

theorem loop_change (u : A ⟶ B) (f a : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.loopAt (change hermitianData u u f) (change hermitianData u u a) = change hermitianData u u
      (gluing.loopAt f a) := by
  rw [loopAt, loopAt, inserted_change, dagger_change, outgoing_as_change, change_comp,
    Category.comp_id, reverseThree_natural, outgoing_as_change]
  rw [← gluing.compose_change u (paired (paired u ((conjugationFunctor).map u)) u) u, change_comp,
    Category.id_comp]

theorem loop_move (u : A ⟶ B) (h : gluing.LoopLaw A) : gluing.LoopLaw B := by
  intro f a
  obtain ⟨f,rfl⟩ := (change hermitianData u u).surjective f
  obtain ⟨a,rfl⟩ := (change hermitianData u u).surjective a
  rw [gluing.loop_change, gluing.straight_change, h]

end BordismGluing

end Wormholes.Spatial.Germ.Outward
