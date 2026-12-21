module

public import Wormholes.SpatialBoundaryIdentifications
public import Wormholes.SpatialKetBoundaryMaps
public import Wormholes.SpatialIncomingDisjointUnion
public import Wormholes.SpatialBraBordism

/-!
# Boundary identifications for the ket and bra bordisms (3.31), (3.33)

For N : A ⟶ B, precompose the incoming identification with ρ_A⁻¹
and partially dualize. This leaves B unchanged and makes Ā outgoing.
The bra bordism is the adjoint of this ket bordism. In terms of the
boundary maps for N†, its Ā component includes the twist θ_{Ā}.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation

theorem Represents.ket {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {d : ComponentMaps componentFunctor B M}
    (h : regionData.Represents forgetArrow x a d) :
    regionData.Represents forgetArrow (ketBordism hermitianData A B x) (nil componentFunctor M)
      (join componentFunctor d (forgetArrow.pullRhoInv A M a)) := by
  refine RepresentsOutgoing.relabelBoundary h (paired (𝟙 B) (invDualRho hermitianData A) ≫
    Boundary.appendEmpty (dual_empty hermitianData) _) _ ?_
  rw [pull_comp, pull_append, pull_pair, pull_id, forgetArrow.pull_invDualRho_pullRhoInv]

theorem Represents.bra {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {d : ComponentMaps componentFunctor B M}
    (h : regionData.Represents forgetArrow (adjointBordism x) d a) :
    regionData.Represents forgetArrow (adjointBordism (ketBordism hermitianData A B x))
      (join componentFunctor d (pull componentFunctor (θ (conjugateBoundary A))
      (forgetArrow.pullRhoInv A M a))) (nil componentFunctor M) := by
  rw [dagger_ketBordism]
  refine RepresentsOutgoing.relabelBoundary h (braBoundaryMap hermitianData hermitianLaws A B) _ ?_
  erw [braBoundaryMap, bra_twist hermitianData hermitianLaws, pull_comp, pull_comp, pull_comp, pull_unitL,
    forgetArrow.incoming_join, pull_swap, pull_pair, pull_id, forgetArrow.pull_bra_pullRhoInv hermitianLaws]

end Realization

end Wormholes.Spatial.Germ.Outward
