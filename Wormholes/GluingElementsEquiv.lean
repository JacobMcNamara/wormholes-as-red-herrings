module

public import Wormholes.GluingElementsByPairs

/-!
# Two equivalent descriptions of gluing for a functor F

Gluing on the sets F(A) is equivalent to an action of gluing
diagrams on the isomorphism classes in the groupoid of elements
with prescribed boundary. Use the natural bijection in GluingElements
in both directions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryFunctor

open CategoryTheory

universe w u v i

variable {Component : Type u} [Groupoid.{v} Component] {F : Boundary.{w} Component ⥤ Type i}
  {A B : Boundary.{w} Component}

open GluingDiagram
local notation "emptyBoundary" => Boundary.empty Component

variable {hermitianData : Boundary.HermitianData Component} {T : Tensor F} {U : Boundary.{w} Component}

namespace PairGluing

variable (gluing : GluingByPairs hermitianData T.union)

theorem empty_eq : outgoingClassEquiv F _ T.empty = gluing.empty := by
  have h : (Boundary.swap (emptyBoundary) (emptyBoundary) : (emptyBoundary).sum (emptyBoundary) ⟶
    (emptyBoundary).sum (emptyBoundary)) =
      𝟙 ((emptyBoundary).sum (emptyBoundary)) := by
    apply Boundary.carry_injective
    ext z : 1
    obtain ⟨i|i, rfl⟩ := (Boundary.split (emptyBoundary) (emptyBoundary)).symm.surjective z <;> exact PEmpty.elim i.1
  have hs := T.union.pair_swap T.symmetric (outgoingClassEquiv F _ T.empty) gluing.empty
  rw [h, relabelBoundary_id] at hs
  apply (relabelBoundary (Boundary.unitL (emptyBoundary))).injective
  rw [gluing.unit, T.unit_outgoingClassEquiv, hs]

def lower (A U : Boundary.{w} Component) (x : F.obj (BoundaryBeforeGluing hermitianData A U)) : F.obj A :=
  (outgoingClassEquiv F A).symm (gluing.gluePair A U (outgoingClassEquiv F _ x))

theorem outgoingClassEquiv_lower (x : F.obj (BoundaryBeforeGluing hermitianData A U)) :
    outgoingClassEquiv F A (lower gluing A U x) = gluing.gluePair A U (outgoingClassEquiv F _ x) := by
  rw [lower, Equiv.apply_symm_apply]

/-- Use the natural bijection to induce the gluing maps on F(A). -/
def ofGluingByPairs : PairGluing hermitianData T where
  gluePair := lower gluing
  zero x := by
    apply (outgoingClassEquiv F _).injective
    rw [outgoingClassEquiv_lower, ← outgoingClassEquiv_natural, gluing.zero]
  natural f g x := by
    apply (outgoingClassEquiv F _).injective
    rw [outgoingClassEquiv_lower, ← outgoingClassEquiv_natural, gluing.natural, ← outgoingClassEquiv_natural,
      outgoingClassEquiv_lower]
  reverse A U x := by
    apply (outgoingClassEquiv F _).injective
    rw [outgoingClassEquiv_lower, ← outgoingClassEquiv_natural, gluing.reverse, outgoingClassEquiv_lower]
  iterate A U V x := by
    apply (outgoingClassEquiv F _).injective
    rw [outgoingClassEquiv_lower, ← outgoingClassEquiv_natural, gluing.iterate, outgoingClassEquiv_lower,
      outgoingClassEquiv_lower]
  disjoint x y := by
    apply (outgoingClassEquiv F _).injective
    rw [outgoingClassEquiv_lower, ← outgoingClassEquiv_natural, ← T.pair_outgoingClassEquiv,
      gluing.disjoint, ← T.pair_outgoingClassEquiv, outgoingClassEquiv_lower]

theorem ofGluingByPairs_toGluingByPairs : (ofGluingByPairs gluing).toGluingByPairs = gluing := by
  refine GluingByPairs.ext (fun A U x => ?_) (empty_eq gluing)
  obtain ⟨x,rfl⟩ := (outgoingClassEquiv F _).surjective x
  exact ((ofGluingByPairs gluing).lift_outgoingClassEquiv x).trans (outgoingClassEquiv_lower gluing x)

theorem ext {P Q : PairGluing hermitianData T} (h : ∀ A U x, P.gluePair A U x = Q.gluePair A U x) :
    P = Q := by
  have he : P.gluePair = Q.gluePair := by funext A U x; exact h A U x
  cases P
  cases Q
  congr

theorem toGluingByPairs_ofGluingByPairs (P : PairGluing hermitianData T) :
    ofGluingByPairs P.toGluingByPairs = P := by
  apply ext
  intro A U x
  apply (outgoingClassEquiv F A).injective
  exact (outgoingClassEquiv_lower P.toGluingByPairs x).trans (P.lift_outgoingClassEquiv x)

/-- Gluing maps for F are equivalent to the action of the gluing diagrams on the corresponding isomorphism classes. -/
def actionEquiv (hermitianData : Boundary.HermitianData Component) (T : Tensor F) :
    PairGluing hermitianData T ≃ GluingAction hermitianData T.union :=
  (Equiv.mk toGluingByPairs ofGluingByPairs toGluingByPairs_ofGluingByPairs
    ofGluingByPairs_toGluingByPairs).trans (GluingByPairs.actionEquiv hermitianData T.union)

end PairGluing

end Wormholes.Spatial.Germ.Outward.BoundaryFunctor
