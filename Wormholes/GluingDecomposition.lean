module

public import Wormholes.GluingCompositionTrace

/-!
# Listing the boundary components that remain and those to be glued

For any gluing diagram A ⟶ B there is an isomorphism
A ≅ B ⊔ (U ⊔ U^∨). The choice of U amounts to choosing an order
and an orientation for each pair of components to be identified.
The boundary B remains after gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

/-- The isomorphism A ≅ B ⊔ (U ⊔ U^∨), with U called `inside`. -/
structure Decomposition (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) where
  inside : Boundary.{w} Component
  split : A ⟶ B.sum (inside.sum (hermitianData.dual inside))

namespace Decomposition

local notation "emptyBoundary" => Boundary.empty Component

def rel (r : Decomposition hermitianData A B) : MatchingRelation hermitianData A B :=
  fun p a b => ∃ x : p.Maps r.inside,
    pull p.componentFunctor r.split (join p.componentFunctor b (p.asOutgoing x x)) = a

def reindex (hermitianData : Boundary.HermitianData Component) (u : A ⟶ B) : Decomposition hermitianData A
    B where
  inside := emptyBoundary
  split := u ≫ Boundary.unitR B ≫
    paired (𝟙 B) (Boundary.appendEmpty (dual_empty hermitianData) emptyBoundary)

def identifyPair (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    Decomposition hermitianData (A.sum (hermitianData.dual A)) emptyBoundary where
  inside := A
  split := Boundary.unitL _

def seq (r : Decomposition hermitianData A B) (s : Decomposition hermitianData B X) :
    Decomposition hermitianData A X where
  inside := s.inside.sum r.inside
  split := r.split ≫ paired s.split (𝟙 _) ≫ Boundary.assoc _ _ _ ≫
    paired (𝟙 X) (shuffle hermitianData s.inside s.inside r.inside r.inside)

def tensor (r : Decomposition hermitianData A B) (s : Decomposition hermitianData X Y) :
    Decomposition hermitianData (A.sum X) (B.sum Y) where
  inside := r.inside.sum s.inside
  split := paired r.split s.split ≫ swapMiddle _ _ _ _ ≫
    paired (𝟙 _) (shuffle hermitianData r.inside r.inside s.inside s.inside)

theorem rel_reindex (hermitianData : Boundary.HermitianData Component) (u : A ⟶ B) :
    (reindex hermitianData u).rel = MatchingRelation.reindex hermitianData u := by
  funext p a b
  apply propext
  change (∃ x : p.Maps emptyBoundary, pull p.componentFunctor _ (join p.componentFunctor b (p.asOutgoing x
    x)) = a) ↔ _
  have e (x : p.Maps emptyBoundary) : pull p.componentFunctor (reindex hermitianData u).split
    (join p.componentFunctor b (p.asOutgoing x x)) =
      pull p.componentFunctor u b := by
    rw [p.empty_eq x]
    simp only [reindex, pull_comp, pull_pair, pull_id, p.asOutgoing_empty, pull_unitR]
  exact ⟨fun ⟨x,hx⟩ => (e x).symm.trans hx,
    fun h => ⟨nil _ _, (e _).trans h⟩⟩

theorem rel_identifyPair (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    (identifyPair hermitianData A).rel = MatchingRelation.identifyPair hermitianData A := by
  funext p a b
  apply propext
  rw [p.empty_eq b]
  change (∃ x : p.Maps A, pull p.componentFunctor (Boundary.unitL _) (join p.componentFunctor
    (nil p.componentFunctor p.target) (p.asOutgoing x x)) = a)
    ↔ p.forgetArrowOfTime.incoming (left p.componentFunctor a) = right p.componentFunctor a
  simp only [pull_unitL]
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨left p.componentFunctor a, by rw [BoundaryTest.asOutgoing, h, join_split]⟩

theorem rel_seq (r : Decomposition hermitianData A B) (s : Decomposition hermitianData B X) :
    (r.seq s).rel = MatchingRelation.seq r.rel s.rel := by
  funext p a x
  apply propext
  have e (c : p.Maps s.inside) (d : p.Maps r.inside) :
      pull p.componentFunctor (r.seq s).split (join p.componentFunctor x (p.asOutgoing (join p.componentFunctor
        c d) (join p.componentFunctor c d))) =
      pull p.componentFunctor r.split (join p.componentFunctor (pull p.componentFunctor s.split
        (join p.componentFunctor x (p.asOutgoing c c))) (p.asOutgoing d d)) := by
    simp only [seq, pull_comp, pull_pair, pull_id, p.pull_shuffle, p.pull_assoc]
  constructor
  · rintro ⟨y, hy⟩
    rw [← join_split p.componentFunctor y, e] at hy
    exact ⟨_, ⟨_,hy⟩, _,rfl⟩
  · rintro ⟨b, ⟨d,hd⟩, c, rfl⟩
    exact ⟨_, (e c d).trans hd⟩

theorem rel_tensor (r : Decomposition hermitianData A B) (s : Decomposition hermitianData X Y) :
    (r.tensor s).rel = MatchingRelation.tensor r.rel s.rel := by
  funext p a b
  apply propext
  induction b using p.cases_pair with
  | h b y =>
    have e (c : p.Maps r.inside) (d : p.Maps s.inside) :
        pull p.componentFunctor (r.tensor s).split (join p.componentFunctor (join p.componentFunctor b y)
          (p.asOutgoing (join p.componentFunctor c d) (join p.componentFunctor c d))) =
        join p.componentFunctor (pull p.componentFunctor r.split (join p.componentFunctor b (p.asOutgoing c c)))
          (pull p.componentFunctor s.split (join p.componentFunctor y (p.asOutgoing d d))) := by
      simp only [tensor, pull_comp, pull_pair, pull_id, p.pull_shuffle, pull_middle]
    constructor
    · rintro ⟨z, hz⟩
      rw [← join_split p.componentFunctor z, e] at hz
      exact ⟨⟨_, congrArg (left p.componentFunctor) hz⟩, ⟨_, congrArg (right p.componentFunctor) hz⟩⟩
    · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
      rw [join_left] at hc
      rw [join_right] at hd
      exact ⟨_, (e c d).trans (by rw [hc, hd, join_split])⟩

/-- A single contraction is a generated gluing diagram. -/
def diagram (r : Decomposition hermitianData A B) : GluingDiagram hermitianData A B :=
  (GluingDiagram.reindex hermitianData r.split).seq
    (((GluingDiagram.reindex hermitianData (𝟙 B)).tensor (GluingDiagram.identifyPair hermitianData r.inside)).seq
      (GluingDiagram.reindex hermitianData (inv (show B ⟶ B.sum emptyBoundary from Boundary.unitR B))))

theorem diagram_rel (r : Decomposition hermitianData A B) : r.diagram.rel = r.rel := by
  funext p a b
  apply propext
  obtain ⟨z, hz⟩ : ∃ z, pull p.componentFunctor r.split z = a :=
    ⟨pull p.componentFunctor (inv r.split) a, by rw [← pull_comp, IsIso.hom_inv_id, pull_id]⟩
  induction z using p.cases_pair with
  | h x y =>
    induction y using p.cases_asOutgoing with
    | h i j =>
      have h := GluingDiagram.Sends.comp (GluingDiagram.sends_reindex (p := p) _ hz)
        (((GluingDiagram.sends_id p x).tensor (GluingDiagram.sends_identifyPair p i j)).comp
          (GluingDiagram.sends_reindex (p := p) _ (p.pull_inv (pull_unitR _ _ x))))
      refine (h b).trans ?_
      simp only [true_and, and_true, rel, ← hz, (pull_injective p.componentFunctor r.split).eq_iff, join_eq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, rfl, rfl⟩
      · rintro ⟨u, rfl, he⟩
        rw [BoundaryTest.asOutgoing, BoundaryTest.asOutgoing, join_eq,
          p.forgetArrowOfTime.incoming_inj.eq_iff] at he
        exact ⟨he.1.symm.trans he.2, rfl⟩

end Decomposition

theorem exists_decomposition (gluingDiagram : GluingDiagram hermitianData A B) : ∃ s :
    Decomposition hermitianData A B, s.rel = gluingDiagram.rel := by
  obtain ⟨_, hr⟩ := gluingDiagram
  induction hr with
  | reindex u => exact ⟨_, Decomposition.rel_reindex hermitianData u⟩
  | identifyPair X => exact ⟨_, Decomposition.rel_identifyPair hermitianData X⟩
  | seq _ _ ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ik
    exact ⟨s.seq t, by rw [Decomposition.rel_seq, hs, ht]⟩
  | tensor _ _ ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ik
    exact ⟨s.tensor t, by rw [Decomposition.rel_tensor, hs, ht]⟩

theorem generated_iff_decomposition (r : MatchingRelation hermitianData A B) :
    MatchingRelation.Generated hermitianData r ↔ ∃ s : Decomposition hermitianData A B, s.rel = r := by
  refine ⟨fun h => exists_decomposition ⟨r,h⟩, ?_⟩
  rintro ⟨s, rfl⟩
  rw [← s.diagram_rel]
  exact s.diagram.generated

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
