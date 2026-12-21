module

public import Wormholes.GluingNaturality

/-!
# Partial composition with a ket bordism (Proposition A.6)

Leave one of the two outgoing boundaries fixed. Partial duality
makes it incoming, so gluing along the other boundary is ordinary
composition. Moving it back requires only reversing the arrow of
time again. This avoids an identity bordism on the fixed boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {unionData : Union boundaryFunctor}

local notation "emptyBoundary" => Boundary.empty Component

namespace GluingAction

open GluingDiagram
variable (gluing : GluingAction hermitianData unionData)

/-- Expose the incoming dual of Y as the second output. -/
def secondOutput (hermitianData : Boundary.HermitianData Component) (X Y : Boundary.{w} Component) :
    X.sum (hermitianData.dual (hermitianData.dual Y)) ⟶ (X.sum Y).sum (hermitianData.dual emptyBoundary) :=
  paired (𝟙 X) (eqToHom (hermitianData.dual_sq Y)) ≫ Boundary.appendEmpty (dual_empty hermitianData) _

/-- Glue g to the first summand of an outgoing boundary. -/
def composeLeft (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (w : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (B.sum Y)) :
    BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (X.sum Y) :=
  relabelBoundary (secondOutput hermitianData X Y) (gluing.compose g (relabelBoundary (inv (secondOutput
    hermitianData B Y)) w))

/-- Glue g to the second summand of an outgoing boundary. -/
def composeRight (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (w : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (Y.sum B)) :
    BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (Y.sum X) :=
  relabelOutgoing hermitianData (Boundary.swap X Y) (gluing.composeLeft g (relabelOutgoing hermitianData
    (Boundary.swap Y B) w))

private theorem pull_secondOutput (p : BoundaryTest hermitianData) (x : p.Maps X) (y : p.Maps Y) :
    pull p.componentFunctor (secondOutput hermitianData X Y) (p.asOutgoing (nil p.componentFunctor p.target)
      (join p.componentFunctor x y)) =
      p.asOutgoing (p.forgetArrowOfTime.incoming y) x := by
  rw [secondOutput, pull_comp, p.asOutgoing_empty, pull_pair, pull_id]
  unfold BoundaryTest.asOutgoing
  rw [p.forgetArrowOfTime.incoming_twice]

private def leftGluing (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (w : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (B.sum Y)) :
    gluing.Gluing (unionData.pair w g) (gluing.composeLeft g w) :=
  (((gluing.rename (inv (secondOutput hermitianData B Y)) w).pair (gluing.keep g)).followedBy
    (gluing.attach g _)).followedBy (gluing.rename (secondOutput hermitianData X Y) _)

private theorem sends_leftGluing (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (w : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (B.sum Y))
    (p : BoundaryTest hermitianData) (b c : p.Maps B) (x : p.Maps X) (y : p.Maps Y) :
    (gluing.leftGluing g w).diagram.Sends p
      (join p.componentFunctor (p.asOutgoing (nil p.componentFunctor p.target) (join p.componentFunctor b y))
        (p.asOutgoing c x))
      (p.asOutgoing (nil p.componentFunctor p.target) (join p.componentFunctor x y)) (b = c) :=
  ((((sends_reindex _ (p.pull_inv (pull_secondOutput p b y))).tensor
    (sends_id p (p.asOutgoing c x))).comp (sends_composition p _ _ _ _)).comp
    (sends_reindex _ (pull_secondOutput p x y))).iff (by simp)

theorem composeLeft_ketBordism (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.composeLeft g (ketBordism hermitianData A B f) = ketBordism hermitianData A X (gluing.compose g
      f) := by
  let l := ((gluing.ket f).pair (gluing.keep g)).followedBy (gluing.leftGluing g _)
  let r := (gluing.attach g f).followedBy (gluing.ket _)
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c x =>
  exact agree (((gluing.sends_ket f p a b).tensor (sends_id p _)).comp
    (gluing.sends_leftGluing g _ p b c x (p.forgetArrowOfTime.pullRhoInv A p.target a)))
    ((sends_composition p a b c x).comp (gluing.sends_ket _ p a x)) (by simp)

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)) (he : TwistExtends boundaryFunctor hermitianData)

include he in
theorem composeRight_ketBordism (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.composeRight (dagger hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws
      regionConjugation f)) (ketBordism hermitianData B X g) =
      ketBordism hermitianData A X (gluing.compose g f) := by
  let s := (gluing.ket g).followedBy (gluing.rename (paired (Boundary.swap X _)
    (𝟙 (hermitianData.dual emptyBoundary))) _)
  let l := (((gluing.swap f g).followedBy (s.pair (gluing.transpose hermitianLaws regionConjugation he
    f))).followedBy
    (gluing.leftGluing _ _)).followedBy (gluing.rename (paired (Boundary.swap _ X)
      (𝟙 (hermitianData.dual emptyBoundary))) _)
  let r := (gluing.attach g f).followedBy (gluing.ket _)
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c x =>
  let n := nil p.componentFunctor p.target
  let a' := p.forgetArrowOfTime.pullRhoInv A p.target a
  let b' := p.forgetArrowOfTime.pullRhoInv B p.target b
  let c' := p.forgetArrowOfTime.pullRhoInv B p.target c
  have t := (gluing.sends_ket g p c x).comp (sends_outgoing n (pull_swap p.componentFunctor x c'))
  exact agree ((((sends_swap _ _).comp (t.tensor (gluing.sends_transpose hermitianLaws regionConjugation he
    f p a b))).comp
    (gluing.sends_leftGluing _ _ p c' b' a' x)).comp (sends_outgoing n (pull_swap p.componentFunctor a' x)))
    ((sends_composition p a b c x).comp (gluing.sends_ket _ p a x))
    (by simp [b', c', (p.forgetArrowOfTime.pullRhoInv B p.target).injective.eq_iff, eq_comm])

end GluingAction
end Wormholes.Spatial.Germ.Outward
