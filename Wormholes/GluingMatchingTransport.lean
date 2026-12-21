module

public import Wormholes.GluingMatchingOrder

/-!
# Transport across a single matched edge

The coefficient at one endpoint determines the other by an invertible
change of label and one reversal. The square condition on the matching
therefore makes one test per edge sufficient.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Matching

variable (m : Matching hermitianData A B) (p : BoundaryTest hermitianData)

local notation "Z" => A.sum (hermitianData.dual B)

/-- The induced exchange of test maps at the paired positions. -/
def matchComponents (z : p.Maps Z) : p.Maps Z :=
  pull p.componentFunctor m.mate (p.forgetArrowOfTime.incoming z)

theorem matchComponents_twice (z : p.Maps Z) : m.matchComponents p (m.matchComponents p z) = z := by
  rw [matchComponents, matchComponents, p.forgetArrowOfTime.incoming_natural, ← pull_comp, m.twice,
    p.forgetArrowOfTime.incoming_twice,
    ← pull_comp, Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id]

/-- Testing invariance of a test map at the other end gives the same condition. -/
theorem other_end (z : p.Maps Z) (i : A.Index ⊕ B.Index)
    (h : m.matchComponents p z i = z i) : m.matchComponents p z (m.next i) = z (m.next i) := by
  have he := (congrFun (m.matchComponents_twice p z) i).trans h.symm
  apply (cancel_epi (p.forgetArrowOfTime.underlyingIso.hom.app ((Z).piece (m.next i)))).mp
  apply (cancel_epi (p.componentFunctor.map (m.mate.onPiece i).hom)).mp
  exact he

/-- The edge isomorphism viewed with a prescribed target index. -/
def label {i j : A.Index ⊕ B.Index} (h : m.next i = j) :
    (Z).piece i ⟶ hermitianData.reverseArrowOfTime.obj ((Z).piece j) :=
  (m.mate.onPiece i).hom ≫ eqToHom (congrArg (fun k => hermitianData.reverseArrowOfTime.obj ((Z).piece k)) h)

theorem matchComponents_at (z : p.Maps Z) {i j : A.Index ⊕ B.Index} (h : m.next i = j) :
    m.matchComponents p z i = p.componentFunctor.map (m.label h) ≫ p.forgetArrowOfTime.underlyingIso.hom.app
      ((Z).piece j) ≫ z j := by
  subst j
  erw [label, eqToHom_refl, Category.comp_id]
  rfl

/-- Recover the original components from their duals using B^∨∨ = B. -/
def removeDual (hermitianData : Boundary.HermitianData Component) {P Q : Component}
    (u : hermitianData.reverseArrowOfTime.obj P ⟶ hermitianData.reverseArrowOfTime.obj Q) :
    P ⟶ Q :=
  eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq P).symm ≫
    hermitianData.reverseArrowOfTime.map u ≫
    eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq Q)

theorem dual_removeDual (hermitianData : Boundary.HermitianData Component) {P Q : Component}
    (u : hermitianData.reverseArrowOfTime.obj P ⟶ hermitianData.reverseArrowOfTime.obj Q) :
    hermitianData.reverseArrowOfTime.map (removeDual hermitianData u) = u := by
  have hu : hermitianData.reverseArrowOfTime.map (hermitianData.reverseArrowOfTime.map u) =
      eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq (hermitianData.reverseArrowOfTime.obj
        P)) ≫ u ≫
        eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq (hermitianData.reverseArrowOfTime.obj
          Q)).symm :=
    Functor.congr_hom hermitianData.reverseArrowOfTime_sq u
  rw [removeDual, hermitianData.reverseArrowOfTime.map_comp, hermitianData.reverseArrowOfTime.map_comp,
    eqToHom_map, eqToHom_map, hu]
  simp

def throughIso (i : B.Index) : B.piece i ≅ A.piece (m.through i) :=
  asIso (removeDual hermitianData (m.label (m.next_target i)))

theorem matchComponents_target (a : p.Maps A) (b : p.Maps B) (i : B.Index)
    (h : p.componentFunctor.map (m.throughIso i).hom ≫ a (m.through i) = b i) :
    m.matchComponents p (p.asOutgoing b a) (Sum.inr i) = p.asOutgoing b a (Sum.inr i) := by
  erw [m.matchComponents_at _ _ (m.next_target i)]
  change p.componentFunctor.map (m.label (m.next_target i)) ≫ p.forgetArrowOfTime.underlyingIso.hom.app
    (A.piece (m.through i)) ≫
    a (m.through i) = p.forgetArrowOfTime.underlyingIso.hom.app (B.piece i) ≫ b i
  have he : hermitianData.reverseArrowOfTime.map (m.throughIso i).hom = m.label (m.next_target i) :=
    dual_removeDual _ _
  rw [← he, ← h]
  exact p.forgetArrowOfTime.underlyingIso.hom.naturality_assoc (m.throughIso i).hom _

variable [LinearOrder A.Index]

def insideIso (e : m.Edge) : hermitianData.reverseArrowOfTime.obj (A.piece e.val.2) ≅ A.piece e.val.1 :=
  (asIso (m.label (m.first e))).symm

theorem matchComponents_inside (a : p.Maps A) (b : p.Maps B) (e : m.Edge)
    (h : p.componentFunctor.map (m.insideIso e).hom ≫ a e.val.1 =
      p.forgetArrowOfTime.underlyingIso.hom.app (A.piece e.val.2) ≫ a e.val.2) :
    m.matchComponents p (p.asOutgoing b a) (Sum.inl e.val.1) = p.asOutgoing b a (Sum.inl e.val.1) := by
  erw [m.matchComponents_at _ _ (m.first e)]
  change p.componentFunctor.map (m.label (m.first e)) ≫ p.forgetArrowOfTime.underlyingIso.hom.app
    (A.piece e.val.2) ≫
    a e.val.2 = a e.val.1
  have he : m.label (m.first e) ≫ (m.insideIso e).hom = 𝟙 _ :=
    (asIso (m.label (m.first e))).hom_inv_id
  erw [← h, ← Category.assoc, ← p.componentFunctor.map_comp, he, p.componentFunctor.map_id, Category.id_comp]

end GluingDiagram.Matching

end Wormholes.Spatial.Germ.Outward
