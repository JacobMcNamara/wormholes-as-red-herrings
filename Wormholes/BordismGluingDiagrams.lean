module

public import Mathlib.CategoryTheory.Types.Basic
public import Wormholes.SpatialForgetArrowOfTime
public import Wormholes.SpatialStructuralBoundaryMaps

/-!
# Gluing pairs of boundary components (§3.1)

An 𝓧-bordism N : A ⟶ B has boundary B ⊔ A^∨ when all components
are taken as outgoing. The proof uses diagrams for two operations
on such a boundary. We can change the identification by an
isomorphism, or identify U with U^∨ and remove this pair from
the boundary. We can repeat these operations or take their
disjoint union. This describes both composition and the
super-trace (3.27).

To compare two diagrams we assign a map to each component and
test whether the maps agree across every identified pair. These
maps are variables in an equality test. They impose no condition
on 𝓧, the bordisms or the partition function. See `Matching` for
the equivalent description by pairs of components, including
the isomorphisms used to match them.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

/-- Choose a functor F from spatial components to sets, a way J
to forget the arrow of time and a set T. We test a component X
by maps F(X) → T. Equality of diagrams is tested for all F, J, T. -/
structure BoundaryTest (hermitianData : Boundary.HermitianData Component) where
  componentFunctor : Component ⥤ Type (max u v)
  forgetArrowOfTime : ForgetArrowOfTime hermitianData componentFunctor
  target : Type (max u v)

abbrev BoundaryTest.Maps (p : BoundaryTest hermitianData) (A : Boundary.{w} Component) :=
    ComponentMaps p.componentFunctor A p.target

/-- A relation on families of test maps before and after gluing.
`Generated` specifies exactly the relations used below. -/
abbrev MatchingRelation (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) :=
  ∀ p : BoundaryTest hermitianData, p.Maps A → p.Maps B → Prop

namespace MatchingRelation

def reindex (hermitianData : Boundary.HermitianData Component) (u : A ⟶ B) : MatchingRelation hermitianData
    A B :=
  fun p a b => pull p.componentFunctor u b = a

/-- Test equality of the maps on A and A^∨ after forgetting
the arrow of time. -/
def identifyPair (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    MatchingRelation hermitianData (A.sum (hermitianData.dual A)) (Boundary.empty Component) :=
  fun p a _ => p.forgetArrowOfTime.incoming (left p.componentFunctor a) = right p.componentFunctor a

def seq (r : MatchingRelation hermitianData A B) (s : MatchingRelation hermitianData B X) :
    MatchingRelation hermitianData A X :=
  fun p a x => ∃ b, r p a b ∧ s p b x

def tensor (r : MatchingRelation hermitianData A B) (s : MatchingRelation hermitianData X Y) :
    MatchingRelation hermitianData (A.sum X) (B.sum Y) :=
  fun p a b => r p (left p.componentFunctor a) (left p.componentFunctor b) ∧ s p (right p.componentFunctor a)
    (right p.componentFunctor b)

inductive Generated (hermitianData : Boundary.HermitianData Component) :
    ∀ {A B : Boundary.{w} Component}, MatchingRelation hermitianData A B → Prop
  | reindex {A B : Boundary.{w} Component} (u : A ⟶ B) : Generated hermitianData (MatchingRelation.reindex
      hermitianData u)
  | identifyPair (A : Boundary.{w} Component) : Generated hermitianData (MatchingRelation.identifyPair
      hermitianData A)
  | seq {A B X : Boundary.{w} Component} {r : MatchingRelation hermitianData A B}
      {s : MatchingRelation hermitianData B X} :
      Generated hermitianData r → Generated hermitianData s → Generated hermitianData (MatchingRelation.seq r s)
  | tensor {A B X Y : Boundary.{w} Component} {r : MatchingRelation hermitianData A B}
      {s : MatchingRelation hermitianData X Y} :
      Generated hermitianData r → Generated hermitianData s → Generated hermitianData (MatchingRelation.tensor
        r s)

end MatchingRelation

/-- A gluing diagram from A to B. Its type records the boundary
before and after identifying pairs. -/
structure GluingDiagram (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component) where
  rel : MatchingRelation hermitianData A B
  generated : MatchingRelation.Generated hermitianData rel

namespace GluingDiagram

def reindex (hermitianData : Boundary.HermitianData Component) (u : A ⟶ B) : GluingDiagram hermitianData A B :=
  ⟨_, .reindex u⟩

def identifyPair (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    GluingDiagram hermitianData (A.sum (hermitianData.dual A)) (Boundary.empty Component) :=
  ⟨_, .identifyPair A⟩

def seq (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ : GluingDiagram hermitianData B X) :
    GluingDiagram hermitianData A X :=
  ⟨_, .seq diagram₁.generated diagram₂.generated⟩

def tensor (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ : GluingDiagram hermitianData X Y) :
    GluingDiagram hermitianData (A.sum X) (B.sum Y) :=
  ⟨_, .tensor diagram₁.generated diagram₂.generated⟩

@[ext] theorem ext {diagram₁ diagram₂ : GluingDiagram hermitianData A B}
    (h : ∀ p a b, diagram₁.rel p a b ↔ diagram₂.rel p a b) : diagram₁ = diagram₂ := by
  have he : diagram₁.rel = diagram₂.rel := by funext p a b; exact propext (h p a b)
  cases diagram₁
  cases diagram₂
  congr

theorem reindex_seq (diagram₁ : GluingDiagram hermitianData A B) : (reindex hermitianData (𝟙 A)).seq diagram₁ =
    diagram₁ := by
  ext p a b
  change (∃ c, pull p.componentFunctor (𝟙 A) c = a ∧ diagram₁.rel p c b) ↔ _
  simp only [pull_id, exists_eq_left]

theorem seq_reindex (diagram₁ : GluingDiagram hermitianData A B) : diagram₁.seq (reindex hermitianData (𝟙 B)) =
    diagram₁ := by
  ext p a b
  change (∃ c, diagram₁.rel p a c ∧ pull p.componentFunctor (𝟙 B) b = c) ↔ _
  simp only [pull_id, exists_eq_right']

theorem assoc (diagram₁ : GluingDiagram hermitianData A B) (diagram₂ : GluingDiagram hermitianData B X)
    (diagram₃ : GluingDiagram hermitianData X Y) :
    (diagram₁.seq diagram₂).seq diagram₃ = diagram₁.seq (diagram₂.seq diagram₃) := by
  ext p a b
  constructor
  · rintro ⟨c, ⟨d, hd, hc⟩, hb⟩
    exact ⟨d, hd, c, hc, hb⟩
  · rintro ⟨d, hd, c, hc, hb⟩
    exact ⟨c, ⟨d, hd, hc⟩, hb⟩

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
