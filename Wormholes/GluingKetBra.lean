module

public import Wormholes.GluingComposition
public import Wormholes.SpatialTracePairing
public import Wormholes.SpatialOutwardTranspose

/-!
# Boundary maps of the ket, bra and transpose of a bordism

In (3.31) precompose the incoming boundary identification with
ρ_A⁻¹ and partially dualize. For the bra in (3.33) this component
also carries θ_{Ā}. For the transpose N̄† the two boundary maps
are interchanged and both use the Hermitian structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {unionData : Union boundaryFunctor}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)

def ket (f : BordismIsoClass boundaryFunctor hermitianData A B) : gluing.Gluing f (ketBordism hermitianData
    A B f) :=
  gluing.rename (paired (𝟙 B) (invDualRho hermitianData A) ≫ Boundary.appendEmpty (dual_empty hermitianData) _) _

def bra (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)) (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.Gluing (dagger hermitianData hermitianLaws regionConjugation f)
      (dagger hermitianData hermitianLaws regionConjugation (ketBordism hermitianData A B f)) :=
  ⟨_, (gluing.reindex _ _).trans (dagger_ketBordism hermitianData hermitianLaws regionConjugation f).symm⟩

def transpose (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))
    (he : TwistExtends boundaryFunctor hermitianData)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) : gluing.Gluing f (dagger hermitianData
      hermitianLaws regionConjugation (bar hermitianData hermitianLaws regionConjugation f)) where
  diagram := GluingDiagram.reindex hermitianData (reverseMap hermitianData A B ≫
    paired (invDualRho hermitianData A) (hermitianData.inverseDualIso (invDualRho hermitianData B)))
  value := by rw [gluing.reindex, dagger_bar_transpose hermitianData hermitianLaws regionConjugation he, change, reverse, relabelBoundary_comp]

open GluingDiagram

theorem sends_ket (f : BordismIsoClass boundaryFunctor hermitianData A B) (p : BoundaryTest hermitianData)
    (a : p.Maps A) (b : p.Maps B) :
    (gluing.ket f).diagram.Sends p (p.asOutgoing a b)
      (p.asOutgoing (nil p.componentFunctor p.target) (join p.componentFunctor b
        (p.forgetArrowOfTime.pullRhoInv A p.target a))) True := by
  apply sends_reindex
  rw [pull_comp, p.asOutgoing_empty, pull_pair, pull_id, p.forgetArrowOfTime.pull_invDualRho_pullRhoInv]
  rfl

theorem sends_bra (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))
    (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (p : BoundaryTest hermitianData) (b : p.Maps B) (a : p.Maps A) :
    (gluing.bra hermitianLaws regionConjugation f).diagram.Sends p (p.asOutgoing b a)
      (p.asOutgoing (join p.componentFunctor b (pull p.componentFunctor (θ (conjugateBoundary A))
        (p.forgetArrowOfTime.pullRhoInv A p.target a))) (nil p.componentFunctor p.target)) True := by
  apply sends_reindex
  unfold BoundaryTest.asOutgoing
  erw [braBoundaryMap, bra_twist hermitianData hermitianLaws, pull_comp, pull_comp, pull_comp, pull_unitL,
    p.forgetArrowOfTime.incoming_join, pull_swap, pull_pair, pull_id, p.forgetArrowOfTime.pull_bra_pullRhoInv
      hermitianLaws]

theorem sends_transpose (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))
    (he : TwistExtends boundaryFunctor hermitianData)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) (p : BoundaryTest hermitianData) (a : p.Maps A)
      (b : p.Maps B) :
    (gluing.transpose hermitianLaws regionConjugation he f).diagram.Sends p (p.asOutgoing a b)
      (p.asOutgoing (p.forgetArrowOfTime.pullRhoInv B p.target b) (p.forgetArrowOfTime.pullRhoInv A p.target
        a)) True := by
  apply sends_reindex
  unfold BoundaryTest.asOutgoing
  rw [pull_comp, pull_pair, ← p.forgetArrowOfTime.incoming_natural,
    p.forgetArrowOfTime.pull_invDualRho_pullRhoInv, p.forgetArrowOfTime.pull_invDualRho_pullRhoInv,
    reverseMap, pull_comp, pull_pair, pull_id, p.forgetArrowOfTime.incoming_twice, ← pull_comp,
    Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id, pull_swap]

end GluingAction

end Wormholes.Spatial.Germ.Outward
