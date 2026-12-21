module

public import Wormholes.GluingComposition
public import Wormholes.SpatialKetBoundaryPullback

/-!
# Partial duality in (3.10)

A bordism A ⊔ B ⟶ X gives a bordism A ⟶ X ⊔ B^∨ by changing
which components of the boundary are incoming. We prove that
this is a bijection on classes and check its naturality for
composition with bordisms at all three boundaries. This works
in the non-unital bordism category.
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


/-- The permutation X ⊔ (A ⊔ B)^∨ ≅ (X ⊔ B^∨) ⊔ A^∨. -/
def partialMap (hermitianData : Boundary.HermitianData Component) (A B X : Boundary.{w} Component) :
    X.sum (hermitianData.dual (A.sum B)) ⟶ (X.sum (hermitianData.dual B)).sum (hermitianData.dual A) :=
  paired (𝟙 X) (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A B)) ≫
    paired (𝟙 X) (Boundary.swap (hermitianData.dual A) (hermitianData.dual B)) ≫
    inv (show _ ⟶ _ from Boundary.assoc X (hermitianData.dual B) (hermitianData.dual A))

def partialDual (hermitianData : Boundary.HermitianData Component) (A B X : Boundary.{w} Component) :
    BordismIsoClass boundaryFunctor hermitianData (A.sum B) X ≃ BordismIsoClass boundaryFunctor hermitianData A
      (X.sum (hermitianData.dual B)) :=
  relabelBoundary (partialMap hermitianData A B X)

namespace GluingDiagram

theorem sends_partial (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) :
    (reindex hermitianData (partialMap hermitianData A B X)).Sends p (p.asOutgoing (join p.componentFunctor
      a b) x)
      (p.asOutgoing a (join p.componentFunctor x (p.forgetArrowOfTime.incoming b))) True := by
  apply sends_reindex
  have hi := p.pull_inv (p.forgetArrowOfTime.incoming_join a b)
  rw [inv_eqToHom] at hi
  unfold BoundaryTest.asOutgoing
  erw [partialMap, pull_comp, pull_comp, p.pull_inv (p.pull_assoc _ _ _),
    pull_pair, pull_id, pull_swap, pull_pair, pull_id, hi]

theorem sends_reverse (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B) :
    (reindex hermitianData (reverseMap hermitianData A B)).Sends p (p.asOutgoing a b)
      (p.asOutgoing (p.forgetArrowOfTime.incoming b) (p.forgetArrowOfTime.incoming a)) True := by
  apply sends_reindex
  unfold BoundaryTest.asOutgoing
  rw [reverseMap, pull_comp, pull_pair, pull_id, p.forgetArrowOfTime.incoming_twice, ← pull_comp,
    Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id, pull_swap]

end GluingDiagram

namespace GluingAction

open GluingDiagram
variable (gluing : GluingAction hermitianData unionData)

def partialDualGluing (f : BordismIsoClass boundaryFunctor hermitianData (A.sum B) X) : gluing.Gluing f
    (partialDual hermitianData A B X f) :=
  gluing.rename (partialMap hermitianData A B X) f

def reversed (f : BordismIsoClass boundaryFunctor hermitianData A B) : gluing.Gluing f (reverse hermitianData
    A B f) :=
  gluing.rename (reverseMap hermitianData A B) f

theorem reverse_compose (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    reverse hermitianData A X (gluing.compose g f) =
      gluing.compose (reverse hermitianData A B f) (reverse hermitianData B X g) := by
  let l := (gluing.attach g f).followedBy (gluing.reversed _)
  let r := (gluing.swap f g).followedBy (((gluing.reversed g).pair (gluing.reversed f)).followedBy
    (gluing.attach _ _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  exact agree ((sends_composition p a b c d).comp (sends_reverse p _ _))
    ((sends_swap _ _).comp (((sends_reverse p c d).tensor
      (sends_reverse p a b)).comp (sends_composition p _ _ _ _)))
    (by simp [p.forgetArrowOfTime.incoming_inj.eq_iff, eq_comm])

theorem partial_natural (f : BordismIsoClass boundaryFunctor hermitianData (A.sum B) X)
    (g : BordismIsoClass boundaryFunctor hermitianData U A) (h : BordismIsoClass boundaryFunctor hermitianData
      V B) (k : BordismIsoClass boundaryFunctor hermitianData X Y) :
    partialDual hermitianData U V Y (gluing.compose k (gluing.compose f (unionData.tensor hermitianData g h))) =
      gluing.compose (unionData.tensor hermitianData k (reverse hermitianData V B h))
        (gluing.compose (partialDual hermitianData A B X f) g) := by
  let l := ((((gluing.product g h).pair (gluing.keep f)).followedBy (gluing.attach _ _)).pair
    (gluing.keep k)).followedBy ((gluing.attach _ _).followedBy (gluing.partialDualGluing _))
  let r := ((gluing.associate g h f).followedBy
    ((gluing.keep g).pair (gluing.swap h f)))
  let s₁ := ((gluing.keep g).pair (gluing.partialDualGluing f)).followedBy (gluing.attach _ _)
  let s₂ := (gluing.swap h k).followedBy (((gluing.keep k).pair (gluing.reversed h)).followedBy
    (gluing.product _ _))
  let s := ((r.followedBy (gluing.unassociate g f h)).pair (gluing.keep k)).followedBy
    ((gluing.associate (unionData.pair g f) h k).followedBy ((s₁.pair s₂).followedBy (gluing.attach _ _)))
  apply l.eq s
  intro p z
  induction z using p.cases_pair with | h z₀ zk =>
  induction z₀ using p.cases_pair with | h z₁ zf =>
  induction z₁ using p.cases_pair with | h zg zh =>
  induction zg using p.cases_asOutgoing with | h a b =>
  induction zh using p.cases_asOutgoing with | h c d =>
  induction zf using p.cases_asOutgoing with | h e x =>
  induction e using p.cases_pair with | h u v =>
  induction zk using p.cases_asOutgoing with | h y t =>
  have hr := (sends_assoc (p.asOutgoing a b) (p.asOutgoing c d) (p.asOutgoing (join p.componentFunctor u v)
    x)).comp
    ((sends_id p _).tensor (sends_swap _ _))
  exact agree
    (((((sends_product p a b c d).tensor (sends_id p _)).comp
      (sends_composition p _ _ (join p.componentFunctor u v) x)).tensor (sends_id p (p.asOutgoing y t))).comp
      ((sends_composition p _ _ _ _).comp (sends_partial p _ _ _)))
    (((hr.comp (sends_unassoc _ _ _)).tensor (sends_id p _)).comp
      ((sends_assoc _ _ _).comp
        (((((sends_id p (p.asOutgoing a b)).tensor (sends_partial p u v x)).comp
          (sends_composition p _ _ _ _)).tensor
          ((sends_swap _ _).comp (((sends_id p (p.asOutgoing y t)).tensor (sends_reverse p c d)).comp
            (sends_product p _ _ _ _)))).comp (sends_composition p _ _ _ _))))
    (by simp [join_eq, p.forgetArrowOfTime.incoming_inj.eq_iff, and_assoc, and_comm, eq_comm])

end GluingAction

end Wormholes.Spatial.Germ.Outward
