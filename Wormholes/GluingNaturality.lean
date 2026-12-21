module

public import Wormholes.GluingKetBra

/-!
# Naturality of ket bordisms and contravariance of the adjoint

Compute the boundary maps after applying (3.31) and composing at
either boundary. Equality of the resulting gluing diagrams gives
the identities for the bordisms themselves.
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


namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)
  (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)) (he : TwistExtends boundaryFunctor hermitianData)
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
local notation "τ" => bar hermitianData hermitianLaws regionConjugation
open GluingDiagram

include he

theorem ketBordism_comp (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData X Y) (x : BordismIsoClass boundaryFunctor hermitianData
    B X) :
    gluing.compose (unionData.tensor hermitianData g (adjointBordism (τ f))) (ketBordism hermitianData B X x) =
      ketBordism hermitianData A Y (gluing.compose (gluing.compose g x) f) := by
  let l := ((gluing.ket x).pair (((gluing.keep g).pair (gluing.transpose hermitianLaws regionConjugation he
    f)).followedBy
    (gluing.product _ _))).followedBy (gluing.attach _ _)
  let r := (gluing.unassociate x g f).followedBy ((gluing.swap (unionData.pair x g) f).followedBy
    (((gluing.keep f).pair (gluing.attach g x)).followedBy
      ((gluing.attach (gluing.compose g x) f).followedBy (gluing.ket _))))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z' =>
  induction z' using p.cases_pair with | h z₁ z₂ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  induction z₂ using p.cases_asOutgoing with | h e k =>
  exact agree
    (((gluing.sends_ket x p a b).tensor (((sends_id p (p.asOutgoing c d)).tensor
      (gluing.sends_transpose hermitianLaws regionConjugation he f p e k)).comp (sends_product p _ _ _ _))).comp
      (sends_composition p _ _ _ _))
    ((sends_unassoc _ _ _).comp ((sends_swap _ _).comp
      (((sends_id p (p.asOutgoing e k)).tensor (sends_composition p a b c d)).comp
        ((sends_composition p e k a d).comp (gluing.sends_ket _ p e d)))))
    (by simp [join_eq, (p.forgetArrowOfTime.pullRhoInv B p.target).injective.eq_iff, eq_comm])

theorem transpose_compose (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    adjointBordism (τ (gluing.compose g f)) = gluing.compose (adjointBordism (τ f)) (adjointBordism (τ g)) := by
  let l := (gluing.attach g f).followedBy (gluing.transpose hermitianLaws regionConjugation he _)
  let r := (gluing.swap f g).followedBy (((gluing.transpose hermitianLaws regionConjugation he g).pair
    (gluing.transpose hermitianLaws regionConjugation he f)).followedBy
    (gluing.attach _ _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  exact agree ((sends_composition p a b c d).comp (gluing.sends_transpose hermitianLaws regionConjugation
    he _ p a d))
    ((sends_swap _ _).comp (((gluing.sends_transpose hermitianLaws regionConjugation he g p c d).tensor
      (gluing.sends_transpose hermitianLaws regionConjugation he f p a b)).comp (sends_composition p _ _ _ _)))
    (by simp [(p.forgetArrowOfTime.pullRhoInv B p.target).injective.eq_iff, eq_comm])

theorem reflection
    (hb : ∀ {A B X} (g : BordismIsoClass boundaryFunctor hermitianData B X)
      (f : BordismIsoClass boundaryFunctor hermitianData A B),
      τ (gluing.compose g f) = gluing.compose (τ g) (τ f))
    (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor hermitianData
      A B) :
    adjointBordism (gluing.compose g f) = gluing.compose (adjointBordism f) (adjointBordism g) := by
  have hh : τ (adjointBordism (gluing.compose g f)) = τ (gluing.compose (adjointBordism f)
    (adjointBordism g)) := by
    rw [hb (adjointBordism f), bar_dagger hermitianData hermitianLaws regionConjugation he,
      bar_dagger hermitianData hermitianLaws regionConjugation he, bar_dagger hermitianData hermitianLaws
      regionConjugation he,
      gluing.transpose_compose hermitianLaws regionConjugation he]
  exact eq_of_heq ((bar_bar_heq hermitianData hermitianLaws regionConjugation _).symm.trans
    ((heq_of_eq (congrArg (bar hermitianData hermitianLaws regionConjugation) hh)).trans (bar_bar_heq
      hermitianData hermitianLaws regionConjugation _)))

end GluingAction

end Wormholes.Spatial.Germ.Outward
