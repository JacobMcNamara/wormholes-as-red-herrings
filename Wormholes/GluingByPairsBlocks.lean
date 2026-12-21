module

public import Wormholes.GluingByPairsLabels

/-!
# Structural maps on paired blocks

Simultaneously relabel a matched pair, reverse its orientation, or
merge two consecutive blocks. The equations use arbitrary test maps on
the unglued components and equal test maps on oppositely directed components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

def blocks (hermitianData : Boundary.HermitianData Component) (f : A ⟶ B) (g : U ⟶ V) :
    BoundaryBeforeGluing hermitianData A U ⟶ BoundaryBeforeGluing hermitianData B V :=
  paired f (paired g (hermitianData.inverseDualIso g))

def flipBlock (hermitianData : Boundary.HermitianData Component) (A U : Boundary.{w} Component) :
    BoundaryBeforeGluing hermitianData A U ⟶ BoundaryBeforeGluing hermitianData A (hermitianData.dual U) :=
  paired (𝟙 A) (reverseMap hermitianData U U)

def merge (hermitianData : Boundary.HermitianData Component) (A U V : Boundary.{w} Component) :
    BoundaryBeforeGluing hermitianData (BoundaryBeforeGluing hermitianData A U) V ⟶
      BoundaryBeforeGluing hermitianData A (U.sum V) :=
  Boundary.assoc _ _ _ ≫ paired (𝟙 A) (shuffle hermitianData U U V V)

variable (p : BoundaryTest hermitianData)

theorem pull_blocks (f : A ⟶ B) (g : U ⟶ V) (b : p.Maps B) (v : p.Maps V) :
    pull p.componentFunctor (blocks hermitianData f g) (join p.componentFunctor b (p.asOutgoing v v)) =
      join p.componentFunctor (pull p.componentFunctor f b) (p.asOutgoing (pull p.componentFunctor g v)
        (pull p.componentFunctor g v)) := by
  rw [blocks, BoundaryTest.asOutgoing, BoundaryTest.asOutgoing, pull_pair, pull_pair,
    p.forgetArrowOfTime.incoming_natural]

theorem pull_flipBlock (a : p.Maps A) (u : p.Maps U) :
    pull p.componentFunctor (flipBlock hermitianData A U) (join p.componentFunctor a (p.asOutgoing
      (p.forgetArrowOfTime.incoming u) (p.forgetArrowOfTime.incoming u))) =
      join p.componentFunctor a (p.asOutgoing u u) := by
  rw [flipBlock, pull_pair, pull_id]
  unfold BoundaryTest.asOutgoing
  rw [reverseMap, pull_comp, pull_pair, pull_id, p.forgetArrowOfTime.incoming_twice, ← pull_comp,
    Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id, pull_swap]

theorem pull_merge (a : p.Maps A) (u : p.Maps U) (v : p.Maps V) :
    pull p.componentFunctor (merge hermitianData A U V) (join p.componentFunctor a (p.asOutgoing
      (join p.componentFunctor u v) (join p.componentFunctor u v))) =
      join p.componentFunctor (join p.componentFunctor a (p.asOutgoing u u)) (p.asOutgoing v v) := by
  rw [merge, pull_comp, pull_pair, pull_id, p.pull_shuffle, p.pull_assoc]

/-- Independent test maps at the unglued components and equal test maps at paired
components still distinguish all isomorphisms into this boundary. -/
theorem boundaryBeforeGluing_ext {f g : X ⟶ BoundaryBeforeGluing hermitianData A U}
    (h : ∀ (p : BoundaryTest hermitianData) (a : p.Maps A) (u : p.Maps U),
      pull p.componentFunctor f (join p.componentFunctor a (p.asOutgoing u u)) = pull p.componentFunctor g
        (join p.componentFunctor a (p.asOutgoing u u))) : f = g := by
  let r : Decomposition hermitianData (BoundaryBeforeGluing hermitianData A U) A := ⟨U,𝟙 _⟩
  have he : paired f (𝟙 (hermitianData.dual A)) = paired g (𝟙 (hermitianData.dual A)) := by
    apply r.separate
    intro K z
    let q := BoundaryTest.signed hermitianData K
    induction z using q.cases_asOutgoing with
    | h a b =>
      rw [r.valid_asOutgoing]
      rintro ⟨u,rfl⟩
      change pull q.componentFunctor _ (q.asOutgoing a (pull q.componentFunctor (𝟙 _)
        (join q.componentFunctor a (q.asOutgoing u u)))) =
        pull q.componentFunctor _ (q.asOutgoing a (pull q.componentFunctor (𝟙 _) (join q.componentFunctor a
          (q.asOutgoing u u))))
      rw [pull_id]
      change pull q.componentFunctor _ (join q.componentFunctor (join q.componentFunctor a (q.asOutgoing u u))
        (q.forgetArrowOfTime.incoming a)) =
        pull q.componentFunctor _ (join q.componentFunctor (join q.componentFunctor a (q.asOutgoing u u))
          (q.forgetArrowOfTime.incoming a))
      erw [pull_pair, pull_pair, h]
  apply BoundaryTest.signed_ext hermitianData
  intro K x
  let q := BoundaryTest.signed hermitianData K
  have hl := congrArg (fun m => pull q.componentFunctor m (join q.componentFunctor x
    (q.forgetArrowOfTime.incoming (left q.componentFunctor x)))) he
  rw [pull_pair, pull_pair, join_eq] at hl
  exact hl.1

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
