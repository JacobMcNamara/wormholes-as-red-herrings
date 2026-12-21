module

public import Wormholes.GluingAction

/-!
# Composition and covariance of the non-unital category

Cutting the middle leg first or last imposes the same two matching
conditions. Changing the identification at a common boundary transports
both sides of its matching equation along the same bijection.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

variable {p : BoundaryTest hermitianData} {a : p.Maps A} {b : p.Maps B} {diagram₁ diagram₂ :
  GluingDiagram hermitianData A B} {P Q : Prop}

theorem agree (h : diagram₁.Sends p a b P) (k : diagram₂.Sends p a b Q) (e : P ↔ Q) :
    ∃ (b : p.Maps B) (P : Prop), diagram₁.Sends p a b P ∧ diagram₂.Sends p a b P :=
  ⟨_,_,h,k.iff e.symm⟩

theorem sends_swap (a : p.Maps A) (b : p.Maps B) :
    (reindex hermitianData (Boundary.swap A B)).Sends p (join p.componentFunctor a b)
      (join p.componentFunctor b a) True :=
  sends_reindex _ (pull_swap _ _ _)

theorem sends_assoc (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) :
    (reindex hermitianData (Boundary.assoc A B X)).Sends p (join p.componentFunctor (join p.componentFunctor
      a b) x)
      (join p.componentFunctor a (join p.componentFunctor b x)) True :=
  sends_reindex _ (p.pull_assoc _ _ _)

theorem sends_unassoc (a : p.Maps A) (b : p.Maps B) (x : p.Maps X) :
    (reindex hermitianData (inv (show _ ⟶ _ from Boundary.assoc A B X))).Sends p
      (join p.componentFunctor a (join p.componentFunctor b x)) (join p.componentFunctor
        (join p.componentFunctor a b) x) True :=
  sends_reindex _ (p.pull_inv (p.pull_assoc _ _ _))

theorem sends_product (p : BoundaryTest hermitianData) (a : p.Maps A) (b : p.Maps B) (x : p.Maps X)
    (y : p.Maps Y) :
    (reindex hermitianData (shuffle hermitianData A B X Y)).Sends p (join p.componentFunctor (p.asOutgoing a b)
      (p.asOutgoing x y))
      (p.asOutgoing (join p.componentFunctor a x) (join p.componentFunctor b y)) True :=
  sends_reindex _ (p.pull_shuffle a b x y)

theorem sends_outgoing {u : B ⟶ X} (a : p.Maps A) {b : p.Maps B} {x : p.Maps X}
    (h : pull p.componentFunctor u x = b) :
    (reindex hermitianData (paired u (𝟙 (hermitianData.dual A)))).Sends p (p.asOutgoing a b)
      (p.asOutgoing a x) True := by
  apply sends_reindex
  rw [BoundaryTest.asOutgoing, BoundaryTest.asOutgoing, pull_pair, pull_id, h]

theorem sends_incoming {u : A ⟶ X} (b : p.Maps B) {a : p.Maps A} {x : p.Maps X}
    (h : pull p.componentFunctor u x = a) :
    (reindex hermitianData (paired (𝟙 B) (hermitianData.inverseDualIso u))).Sends p (p.asOutgoing a b)
      (p.asOutgoing x b) True := by
  apply sends_reindex
  rw [BoundaryTest.asOutgoing, BoundaryTest.asOutgoing, pull_pair,
    pull_id, ← p.forgetArrowOfTime.incoming_natural, h]

end GluingDiagram

variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {unionData : Union boundaryFunctor}


namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)

open GluingDiagram

theorem compose_assoc (h : BordismIsoClass boundaryFunctor hermitianData X Y)
    (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor hermitianData
    A B) :
    gluing.compose (gluing.compose h g) f = gluing.compose h (gluing.compose g f) := by
  let l := (gluing.associate f g h).followedBy (((gluing.keep f).pair (gluing.attach h g)).followedBy
    (gluing.attach (gluing.compose h g) f))
  let r := ((gluing.attach g f).pair (gluing.keep h)).followedBy (gluing.attach h (gluing.compose g f))
  apply l.eq r
  intro p v
  induction v using p.cases_pair with | h v₁ v₂ =>
  induction v₁ using p.cases_pair with | h v₀ v₁ =>
  induction v₀ using p.cases_asOutgoing with | h a b =>
  induction v₁ using p.cases_asOutgoing with | h c d =>
  induction v₂ using p.cases_asOutgoing with | h e k =>
  exact agree
    ((sends_assoc _ _ _).comp (((sends_id p (p.asOutgoing a b)).tensor
      (sends_composition p c d e k)).comp (sends_composition p a b c k)))
    (((sends_composition p a b c d).tensor (sends_id p (p.asOutgoing e k))).comp
      (sends_composition p a d e k)) (by simp [and_comm])

theorem compose_relabelOutgoing (u : X ⟶ Y) (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.compose (relabelOutgoing hermitianData u g) f = relabelOutgoing hermitianData u (gluing.compose
      g f) := by
  let l := ((gluing.keep f).pair (gluing.rename (paired u (𝟙 (hermitianData.dual B))) g)).followedBy
    (gluing.attach (relabelOutgoing hermitianData u g) f)
  let r := (gluing.attach g f).followedBy (gluing.rename (paired u (𝟙 (hermitianData.dual A))) _)
  apply l.eq r
  intro p v
  induction v using p.cases_pair with | h v₀ v₁ =>
  induction v₀ using p.cases_asOutgoing with | h a b =>
  induction v₁ using p.cases_asOutgoing with | h c d =>
  have hu : pull p.componentFunctor u (pull p.componentFunctor (inv u) d) = d := by
    rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  exact agree (((sends_id p (p.asOutgoing a b)).tensor (sends_outgoing c hu)).comp (sends_composition p _ _ _ _))
    ((sends_composition p a b c d).comp (sends_outgoing a hu)) (by simp)

/-- The composite depends only on the identification of the two
boundaries with one another. The choice of the common B cancels. -/
theorem comp_relabel (u : B ⟶ Y) (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.compose (relabelIncoming hermitianData u g) (relabelOutgoing hermitianData u f) =
      gluing.compose g f := by
  let l := ((gluing.rename (paired u (𝟙 (hermitianData.dual A))) f).pair
    (gluing.rename (paired (𝟙 X) (hermitianData.inverseDualIso u)) g)).followedBy (gluing.attach
      (relabelIncoming hermitianData u g) (relabelOutgoing hermitianData u f))
  apply l.eq (gluing.attach g f)
  intro p v
  induction v using p.cases_pair with | h v₀ v₁ =>
  induction v₀ using p.cases_asOutgoing with | h a b =>
  induction v₁ using p.cases_asOutgoing with | h c d =>
  have hu (x : p.Maps B) : pull p.componentFunctor u (pull p.componentFunctor (inv u) x) = x := by
    rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  exact agree (((sends_outgoing a (hu b)).tensor (sends_incoming d (hu c))).comp
    (sends_composition p _ _ _ _)) (sends_composition p a b c d) (by simp [(pull_injective p.componentFunctor (inv u)).eq_iff])

end GluingAction

end Wormholes.Spatial.Germ.Outward
