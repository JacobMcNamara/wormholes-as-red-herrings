module

public import Wormholes.GluingElementsByPairs

/-!
# Composition by gluing the common boundary

Given f ∈ F(B ⊔ A^∨) and g ∈ F(X ⊔ B^∨), reorder the disjoint
union and identify the two copies of B. This computes composition
in the presentation with all components outgoing, as in (3.10).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)

universe w u v i

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

namespace GluingDiagram

/-- Exchange the first and third of four blocks. -/
def exchangeOutputs (B D X E : Boundary.{w} Component) :
    (B.sum D).sum (X.sum E) ⟶ (X.sum D).sum (B.sum E) :=
  swapMiddle B D X E ≫ paired (Boundary.swap B X) (𝟙 (D.sum E)) ≫ swapMiddle X B D E

theorem sends_gluePair (p : BoundaryTest hermitianData) (x : p.Maps X) (a b : p.Maps A) :
    (gluePair hermitianData X A).Sends p (join p.componentFunctor x (p.asOutgoing a b)) x (b = a) := by
  intro z
  rw [rel_gluePair]
  simp only [BoundaryTest.asOutgoing, join_eq, p.forgetArrowOfTime.incoming_inj.eq_iff]
  constructor
  · rintro ⟨_,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,rfl,rfl⟩

theorem composition_eq_gluePair (hermitianData : Boundary.HermitianData Component) (A B X :
    Boundary.{w} Component) :
    composition hermitianData A B X = (reindex hermitianData (exchangeOutputs B (hermitianData.dual A) X
      (hermitianData.dual B))).seq
      (gluePair hermitianData (X.sum (hermitianData.dual A)) B) := by
  apply ext_sends
  intro p z
  induction z using p.cases_pair with
  | h f g =>
  induction f using p.cases_asOutgoing with
  | h a b =>
  induction g using p.cases_asOutgoing with
  | h c x =>
  refine ⟨_,_,sends_composition p a b c x, ?_⟩
  refine (Sends.comp (sends_reindex _ ?_) (sends_gluePair p (p.asOutgoing a x) c b)).iff
    (by simp)
  simp only [exchangeOutputs, BoundaryTest.asOutgoing, pull_comp, pull_middle, pull_pair, pull_id, pull_swap]

end GluingDiagram

namespace BoundaryFunctor.PairGluing

variable {F : Boundary.{w} Component ⥤ Type i} {T : Tensor F} (S : PairGluing hermitianData T)

/-- Compose by disjoint union, exchange, and gluing along B. -/
def compose (g : F.obj (X.sum (hermitianData.dual B))) (f : F.obj (B.sum (hermitianData.dual A))) :
    F.obj (X.sum (hermitianData.dual A)) :=
  S.gluePair _ B (F.map (GluingDiagram.exchangeOutputs B (hermitianData.dual A) X (hermitianData.dual B))
    (T.pair f g))

theorem compose_outgoingClassEquiv (g : F.obj (X.sum (hermitianData.dual B)))
    (f : F.obj (B.sum (hermitianData.dual A))) :
    S.toAction.compose (A := A) (B := B) (X := X) (outgoingClassEquiv F _ g) (outgoingClassEquiv F _ f) =
      outgoingClassEquiv F _ (S.compose g f) := by
  rw [GluingAction.compose, GluingDiagram.composition_eq_gluePair, GluingAction.seq, GluingAction.reindex,
    T.pair_outgoingClassEquiv, outgoingClassEquiv_natural, S.act_gluePair_outgoingClassEquiv]
  rfl

end BoundaryFunctor.PairGluing

end Wormholes.Spatial.Germ.Outward
