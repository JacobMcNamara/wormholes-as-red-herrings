module

public import Wormholes.SpatialOutwardTwist
public import Wormholes.SpatialOutwardBarDual

/-!
# Conjugation commutes with the adjoint

Conjugating the two Hermitian structures in the formula for N†
introduces twists at both boundaries. The 𝓧-isomorphism extending
the two twists across N removes them by (3.23)–(3.24).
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

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

theorem bar_dagger_change (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws regionConjugation x) =
      change hermitianData (Boundary.twist hermitianData.twistIso (conjugateBoundary B))
        (Boundary.twist hermitianData.twistIso (conjugateBoundary A))
        (dagger hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws
          regionConjugation x)) := by
  rw [dagger, bar_change, conjugate_rho_inv hermitianData hermitianLaws, conjugate_rho_inv hermitianData
    hermitianLaws,
    ← change_comp, bar_reverse, ← change_comp]
  rfl

theorem bar_dagger (h : TwistExtends boundaryFunctor hermitianData) (x : BordismIsoClass boundaryFunctor
    hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws regionConjugation
      x) = dagger hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws
      regionConjugation x) := by
  rw [bar_dagger_change, simultaneous hermitianData hermitianLaws h]

end Wormholes.Spatial.Germ.Outward
