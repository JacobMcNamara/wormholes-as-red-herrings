module

public import Wormholes.GluingElementsTensor
public import Wormholes.GluingByPairsEquiv

/-!
# Gluing on a functor on boundaries

Give maps F(A ⊔ (U ⊔ U^∨)) → F(A) satisfying the gluing
identities. Through the natural bijection in GluingElements
these induce gluing on isomorphism classes of objects of the
groupoid of elements with given boundary.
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

/-- The maps identifying the two copies of U and their compatibility with disjoint union and boundary identifications. -/
structure PairGluing (hermitianData : Boundary.HermitianData Component) (T : Tensor F) where
  gluePair : ∀ (A U : Boundary.{w} Component), F.obj (BoundaryBeforeGluing hermitianData A U) → F.obj A
  zero : ∀ {A} (x : F.obj A), gluePair A (emptyBoundary) (F.map (pad hermitianData A) x) = x
  natural : ∀ {A B U V} (f : A ⟶ B) (g : U ⟶ V) x,
    gluePair B V (F.map (blocks hermitianData f g) x) = F.map f (gluePair A U x)
  reverse : ∀ A U x, gluePair A (hermitianData.dual U) (F.map (flipBlock hermitianData A U) x) = gluePair A U x
  iterate : ∀ A U V x, gluePair A (U.sum V) (F.map (merge hermitianData A U V) x) =
    gluePair A U (gluePair (BoundaryBeforeGluing hermitianData A U) V x)
  disjoint : ∀ {A B U} (x : F.obj A) (y : F.obj (BoundaryBeforeGluing hermitianData B U)),
    gluePair (A.sum B) U (F.map (isolate hermitianData A B U) (T.pair x y)) = T.pair x (gluePair B U y)

namespace PairGluing

variable (S : PairGluing hermitianData T)

def lift (A U : Boundary.{w} Component) (x : OutgoingIsoClass (projection F)
    (BoundaryBeforeGluing hermitianData A U)) :
    OutgoingIsoClass (projection F) A :=
  outgoingClassEquiv F A (S.gluePair A U ((outgoingClassEquiv F _).symm x))

theorem lift_outgoingClassEquiv (x : F.obj (BoundaryBeforeGluing hermitianData A U)) :
    S.lift A U (outgoingClassEquiv F _ x) = outgoingClassEquiv F A (S.gluePair A U x) := by
  rw [lift, Equiv.symm_apply_apply]

/-- Gluing on the groupoid of elements, on classes relative to the remaining boundary. -/
def toGluingByPairs : GluingByPairs hermitianData T.union where
  symm := T.symmetric
  assoc := T.associative
  empty := outgoingClassEquiv F _ T.empty
  unit := T.unit_outgoingClassEquiv
  gluePair := S.lift
  zero {A} x := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F A).surjective x
    rw [outgoingClassEquiv_natural, S.lift_outgoingClassEquiv, S.zero]
  natural f g x := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F _).surjective x
    rw [outgoingClassEquiv_natural, S.lift_outgoingClassEquiv, S.natural, S.lift_outgoingClassEquiv,
      outgoingClassEquiv_natural]
  reverse A U x := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F _).surjective x
    rw [outgoingClassEquiv_natural, S.lift_outgoingClassEquiv, S.reverse, S.lift_outgoingClassEquiv]
  iterate A U V x := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F _).surjective x
    rw [outgoingClassEquiv_natural, S.lift_outgoingClassEquiv, S.iterate, S.lift_outgoingClassEquiv,
      S.lift_outgoingClassEquiv]
  disjoint x y := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F _).surjective x
    obtain ⟨y,rfl⟩ := (outgoingClassEquiv F _).surjective y
    rw [T.pair_outgoingClassEquiv, outgoingClassEquiv_natural, S.lift_outgoingClassEquiv, S.disjoint,
      S.lift_outgoingClassEquiv, T.pair_outgoingClassEquiv]

def toAction : GluingAction hermitianData T.union :=
  S.toGluingByPairs.toAction

theorem act_gluePair_outgoingClassEquiv (x : F.obj (BoundaryBeforeGluing hermitianData A U)) :
    S.toAction.act (GluingDiagram.gluePair hermitianData A U) (outgoingClassEquiv F _ x) =
      outgoingClassEquiv F A (S.gluePair A U x) := by
  rw [toAction, GluingByPairs.act_gluePair]
  exact S.lift_outgoingClassEquiv x

end PairGluing

end Wormholes.Spatial.Germ.Outward.BoundaryFunctor
