module

public import Wormholes.GluingKetBra
public import Wormholes.GluingInterchange
public import Wormholes.SpatialKetContractionBoundary

/-!
# The two sides of the three-leg gluing

Both sides have the same twisted Hermitian identification on the
middle leg. In the matching equations it cancels by injectivity.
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
  (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)) (he : TwistExtends boundaryFunctor hermitianData)
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
open GluingDiagram

def outgoingTriple (f a : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.Gluing (unionData.pair f a) (relabelOutgoing hermitianData (BordismGluing.reverseThree hermitianData
      A) (Realization.triple unionData f a)) :=
  ((gluing.ket f).pair (gluing.keep a)).followedBy ((gluing.product _ _).followedBy
    ((gluing.rename (paired (𝟙 _) (hermitianData.inverseDualIso (Groupoid.inv (show A ⟶
      (emptyBoundary).sum A from Boundary.unitL A)))) _).followedBy
      (gluing.rename (paired (BordismGluing.reverseThree hermitianData A) (𝟙 (hermitianData.dual A))) _)))

def incomingTriple (g c : BordismIsoClass boundaryFunctor hermitianData A A) : gluing.Gluing (unionData.pair
    (adjointBordism g) (adjointBordism c))
    (relabelOutgoing hermitianData (Groupoid.inv (show A ⟶ (emptyBoundary).sum A from Boundary.unitL A))
      (unionData.tensor hermitianData (adjointBordism (ketBordism hermitianData A A g)) (adjointBordism c))) :=
  ((gluing.bra hermitianLaws regionConjugation g).pair (gluing.keep (adjointBordism c))).followedBy
    ((gluing.product _ _).followedBy
    (gluing.rename (paired (Groupoid.inv (show A ⟶ (emptyBoundary).sum A from Boundary.unitL A)) (𝟙 _)) _))

include hermitianLaws in
theorem sends_outgoingTriple (f a : BordismIsoClass boundaryFunctor hermitianData A A)
    (p : BoundaryTest hermitianData)
    (d e a₀ a₁ : p.Maps A) : (gluing.outgoingTriple f a).diagram.Sends p
      (join p.componentFunctor (p.asOutgoing d e) (p.asOutgoing a₀ a₁))
      (p.asOutgoing a₀ (join p.componentFunctor (join p.componentFunctor a₁ (pull p.componentFunctor (θ
        (conjugateBoundary A)) (p.forgetArrowOfTime.pullRhoInv A p.target d))) e)) True := by
  have ht : θ (conjugateBoundary A) ≫ θ (conjugateBoundary A) = 𝟙 (conjugateBoundary A) :=
    (hermitianData.family_laws hermitianLaws).square _
  refine (((gluing.sends_ket f p d e).tensor (sends_id p (p.asOutgoing a₀ a₁))).comp
    ((sends_product p _ _ _ _).comp
      ((sends_incoming _ (p.pull_inverse (pull_unitL _ _ a₀))).comp (sends_outgoing a₀ ?_)))).iff
        (by simp)
  rw [pull_reverseThree, ← pull_comp, ht, pull_id]

theorem sends_incomingTriple (g c : BordismIsoClass boundaryFunctor hermitianData A A)
    (p : BoundaryTest hermitianData)
    (v t c₀ c₁ : p.Maps A) : (gluing.incomingTriple hermitianLaws regionConjugation g c).diagram.Sends p
      (join p.componentFunctor (p.asOutgoing v t) (p.asOutgoing c₀ c₁))
      (p.asOutgoing (join p.componentFunctor (join p.componentFunctor v (pull p.componentFunctor (θ
        (conjugateBoundary A)) (p.forgetArrowOfTime.pullRhoInv A p.target t))) c₀) c₁) True :=
  (((gluing.sends_bra hermitianLaws regionConjugation g p v t).tensor (sends_id p (p.asOutgoing c₀ c₁))).comp
    ((sends_product p _ _ _ _).comp
      (sends_outgoing _ (p.pull_inverse (pull_unitL _ _ c₁))))).iff (by simp)

def successive (f a g c : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.Gluing (unionData.pair (unionData.pair f a) (unionData.pair g c)) (gluing.compose c (gluing.compose
      (gluing.compose f g) a)) :=
  (gluing.middle f a g c).followedBy
    ((((gluing.swap f g).followedBy (gluing.attach f g)).pair (gluing.keep (unionData.pair a c))).followedBy
      ((gluing.unassociate (gluing.compose f g) a c).followedBy
        ((((gluing.swap (gluing.compose f g) a).followedBy (gluing.attach _ _)).pair (gluing.keep c)).followedBy
          (gluing.attach _ _))))

theorem sends_successive (f a g c : BordismIsoClass boundaryFunctor hermitianData A A)
    (p : BoundaryTest hermitianData)
    (d e a₀ a₁ v t c₀ c₁ : p.Maps A) :
    (gluing.successive f a g c).diagram.Sends p
      (join p.componentFunctor (join p.componentFunctor (p.asOutgoing d e) (p.asOutgoing a₀ a₁))
        (join p.componentFunctor (p.asOutgoing v t) (p.asOutgoing c₀ c₁)))
      (p.asOutgoing a₀ c₁) (t = d ∧ a₁ = v ∧ e = c₀) :=
  ((gluing.sends_middle f a g c p _ _ _ _).comp
    ((((sends_swap _ _).comp (sends_composition p v t d e)).tensor
      (sends_id p (join p.componentFunctor (p.asOutgoing a₀ a₁) (p.asOutgoing c₀ c₁)))).comp
      ((sends_unassoc _ _ _).comp
        ((((sends_swap _ _).comp (sends_composition p a₀ a₁ v e)).tensor
          (sends_id p (p.asOutgoing c₀ c₁))).comp (sends_composition p _ _ _ _))))).iff (by simp)

theorem straighten (hm : ConjugationDisjointUnion hermitianData.bar regionConjugation unionData) (f g a c :
    BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.compose (adjointBordism (Realization.triple unionData g c)) (relabelOutgoing hermitianData
      (BordismGluing.reverseThree hermitianData A) (Realization.triple unionData f a)) =
      gluing.compose (adjointBordism c) (gluing.compose (gluing.compose f (adjointBordism g)) a) := by
  have h : adjointBordism (Realization.triple unionData g c) = relabelOutgoing hermitianData (Groupoid.inv
    (show A ⟶ (emptyBoundary).sum A from Boundary.unitL A)) (unionData.tensor hermitianData (adjointBordism
    (ketBordism hermitianData A A g)) (adjointBordism c)) := by
    rw [Realization.triple, incoming_as_change, dagger_change, ← outgoing_as_change,
      dagger_tensor hermitianData hermitianLaws regionConjugation unionData hm]
  rw [h]
  let l := ((gluing.outgoingTriple f a).pair (gluing.incomingTriple hermitianLaws regionConjugation g
    c)).followedBy (gluing.attach _ _)
  apply l.eq (gluing.successive f a (adjointBordism g) (adjointBordism c))
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_pair with | h zf za =>
  induction z₁ using p.cases_pair with | h zg zc =>
  induction zf using p.cases_asOutgoing with | h d e =>
  induction za using p.cases_asOutgoing with | h a₀ a₁ =>
  induction zg using p.cases_asOutgoing with | h v t =>
  induction zc using p.cases_asOutgoing with | h c₀ c₁ =>
  exact agree (((gluing.sends_outgoingTriple hermitianLaws f a p d e a₀ a₁).tensor
      (gluing.sends_incomingTriple hermitianLaws regionConjugation g c p v t c₀ c₁)).comp (sends_composition
        p _ _ _ _))
    (gluing.sends_successive f a (adjointBordism g) (adjointBordism c) p d e a₀ a₁ v t c₀ c₁)
    (by simp only [true_and, join_eq, (pull_injective p.componentFunctor (T := p.target) (θ (conjugateBoundary A))).eq_iff,
          (p.forgetArrowOfTime.pullRhoInv A p.target).injective.eq_iff]
        rw [and_assoc, eq_comm (a := d), and_left_comm])

end GluingAction

end Wormholes.Spatial.Germ.Outward
