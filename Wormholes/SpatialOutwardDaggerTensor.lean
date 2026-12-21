module

public import Wormholes.SpatialOutwardDagger
public import Wormholes.SpatialOutwardBarTensor
public import Wormholes.SpatialOutwardReverseTensor

/-!
# The dagger preserves disjoint unions

The boundary identification for the dagger of a disjoint union
uses ρ on each component. It agrees with the identification for
the disjoint union of the two daggers.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Wormholes.Spatial.Boundary (paired map_sum)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B X Y : Boundary.{w} Component}

local notation "ρ" => hermitianData.rhoAt rfl
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

private theorem inverse_transport {P Q U V : Boundary.{w} Component}
    (f : P ⟶ Q) (h : Q = U) (k : U = V) :
    (f ≫ eqToHom h ≫ eqToHom k) ≫ eqToHom k.symm ≫ eqToHom h.symm ≫ Groupoid.inv f = 𝟙 P := by
  subst U V
  simp

theorem rho_inverse_pair (A X : Boundary.{w} Component) :
    eqToHom (map_sum hermitianData.reverseArrowOfTime (conjugateBoundary A) (conjugateBoundary X)).symm ≫
      hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.bar A X).symm) ≫ Groupoid.inv (ρ (A.sum X)) =
    paired (Groupoid.inv (ρ A)) (Groupoid.inv (ρ X)) := by
  have hp : ρ (A.sum X) ≫ hermitianData.inverseDualIso (eqToHom (map_sum hermitianData.bar A X)) ≫
      eqToHom (map_sum hermitianData.reverseArrowOfTime (conjugateBoundary A) (conjugateBoundary X)) =
        paired (ρ A) (ρ X) := by
    rw [rho_family, rho_family, rho_family]
    exact Boundary.rhoFamily_pair hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho A X
  apply (cancel_epi (paired (ρ A) (ρ X))).mp
  rw [Boundary.pair_comp, Groupoid.comp_inv, Groupoid.comp_inv, Boundary.pair_id, ← hp]
  unfold Boundary.HermitianData.inverseDualIso
  erw [eqToHom_map, eqToHom_map]
  exact inverse_transport (ρ (A.sum X)) (congrArg hermitianData.dual (map_sum hermitianData.bar A X))
    (map_sum hermitianData.reverseArrowOfTime (conjugateBoundary A) (conjugateBoundary X))

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

theorem dagger_tensor (unionData : Union boundaryFunctor) (hm : ConjugationDisjointUnion hermitianData.bar
    regionConjugation unionData)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData
      X Y) :
    dagger hermitianData hermitianLaws regionConjugation (unionData.tensor hermitianData x y) =
      unionData.tensor hermitianData (dagger hermitianData hermitianLaws regionConjugation x)
      (dagger hermitianData hermitianLaws regionConjugation y) := by
  rw [dagger, dagger, dagger, bar_tensor hermitianData hermitianLaws regionConjugation unionData hm,
    reverse_change, reverse_tensor hermitianData unionData]
  erw [change_comp, change_comp, unionData.tensor_change, rho_inverse_pair, rho_inverse_pair]
  rfl

end Wormholes.Spatial.Germ.Outward
