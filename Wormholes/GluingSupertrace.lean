module

public import Wormholes.GluingComposition

/-!
# The super-trace (3.27) and disjoint union of closed bordisms

Glue the two ends directly to obtain str_Bord. Identify corresponding
boundary components to prove cyclicity and

    str_Bord((f ⊔ g) ∘ s_{A,A}) = str_Bord(f ∘ g).

Composition along the empty boundary is disjoint union. It gives the
commutative multiplication on closed bordisms.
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

local notation "emptyBoundary" => Boundary.empty Component

namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)

open GluingDiagram

theorem supertrace_empty (f : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary)) :
    gluing.supertrace f = f := by
  apply (gluing.supertraceGluing f).eq (gluing.keep f)
  intro p z
  induction z using p.cases_asOutgoing with | h a b =>
  rw [p.empty_eq a, p.empty_eq b]
  exact agree (sends_supertrace p _ _) (sends_id p _) (by simp)

theorem cyclic (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData B A) :
    gluing.supertrace (gluing.compose g f) = gluing.supertrace (gluing.compose f g) := by
  let l := (gluing.attach g f).followedBy (gluing.supertraceGluing _)
  let r := (gluing.swap f g).followedBy ((gluing.attach f g).followedBy (gluing.supertraceGluing _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  exact agree ((sends_composition p a b c d).comp (sends_supertrace p _ _))
    ((sends_swap _ _).comp ((sends_composition p c d a b).comp (sends_supertrace p _ _)))
    (by simp [and_comm])

theorem cross (f g : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.supertrace (relabelIncoming hermitianData (Boundary.swap A A)
      (unionData.tensor hermitianData f g)) = gluing.supertrace (gluing.compose f g) := by
  let u := paired (𝟙 (A.sum A)) (hermitianData.inverseDualIso (A := A.sum A) (B := A.sum A) (Boundary.swap A A))
  let l := (gluing.product f g).followedBy ((gluing.rename u _).followedBy (gluing.supertraceGluing _))
  let r := (gluing.swap f g).followedBy ((gluing.attach f g).followedBy (gluing.supertraceGluing _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  exact agree ((sends_product p a b c d).comp
      ((sends_incoming _ (pull_swap p.componentFunctor a c)).comp (sends_supertrace p _ _)))
    ((sends_swap _ _).comp ((sends_composition p c d a b).comp (sends_supertrace p _ _)))
    (by simp [join_eq, and_comm])

theorem supertrace_pair (f : BordismIsoClass boundaryFunctor hermitianData A A)
    (g : BordismIsoClass boundaryFunctor hermitianData B B) :
    gluing.supertrace (unionData.tensor hermitianData f g) = gluing.compose (gluing.supertrace f)
      (gluing.supertrace g) := by
  let l := (gluing.product f g).followedBy (gluing.supertraceGluing _)
  let r := (gluing.swap f g).followedBy (((gluing.supertraceGluing g).pair (gluing.supertraceGluing
    f)).followedBy (gluing.attach _ _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  exact agree ((sends_product p a b c d).comp (sends_supertrace p _ _))
    ((sends_swap _ _).comp (((sends_supertrace p c d).tensor (sends_supertrace p a b)).comp
      (sends_composition p _ _ _ _))) (by simp [join_eq, and_comm])

/-- The empty bordism ∅ ⟶ ∅. This is the unit for disjoint union. -/
def emptyBordism : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary) :=
    prepare hermitianData (emptyBoundary) gluing.empty

theorem unit_left : unionData.UnitLeft hermitianData gluing.emptyBordism := by
  intro A x
  rw [emptyBordism, Equiv.symm_apply_apply, gluing.unit]

theorem empty_compose (f : BordismIsoClass boundaryFunctor hermitianData A (emptyBoundary)) :
    gluing.compose gluing.emptyBordism f = f := by
  let u := Boundary.appendEmpty (dual_empty hermitianData) (emptyBoundary)
  let start : gluing.Gluing f (unionData.pair gluing.empty f) := ⟨_, (gluing.reindex _ _).trans (gluing.unit f)⟩
  let l := start.followedBy ((gluing.swap _ _).followedBy
    (((gluing.keep f).pair (gluing.rename u gluing.empty)).followedBy (gluing.attach gluing.emptyBordism f)))
  apply l.eq (gluing.keep f)
  intro p z
  induction z using p.cases_asOutgoing with | h a b =>
  rw [p.empty_eq b]
  exact agree
    ((sends_reindex _ (pull_unitL _ _ (p.asOutgoing a _))).comp
      ((sends_swap _ _).comp (((sends_id p _).tensor
        (sends_reindex _ (p.asOutgoing_empty emptyBoundary (nil p.componentFunctor p.target)))).comp
          (sends_composition p _ _ _ _))))
    (sends_id p _) (by simp)

theorem closed_comm (f g : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) :
    gluing.compose f g = gluing.compose g f := by
  simpa only [gluing.supertrace_empty] using gluing.cyclic g f

@[instance_reducible] def closedMonoid : CommMonoid (BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) where
  one := gluing.emptyBordism
  mul := gluing.compose
  mul_assoc := gluing.compose_assoc
  mul_comm := gluing.closed_comm
  one_mul := gluing.empty_compose
  mul_one f := (gluing.closed_comm f gluing.emptyBordism).trans (gluing.empty_compose f)

end GluingAction

end Wormholes.Spatial.Germ.Outward
