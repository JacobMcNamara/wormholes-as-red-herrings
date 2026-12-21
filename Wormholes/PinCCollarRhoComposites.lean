module

public import Wormholes.PinCCollarIsoDuality

/-!
# The identity and the twist on the Pinᶜ bundle

The composites of Hermitian structures act on the same total space.
One acts by the identity and the other by the central element [−1,1] = [1,−1].
The target is the twice conjugated object, so `doubleConjugation` writes the
identity using its equality with the original object.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B C D : CollarWithReflections.{r,l,u,v,m,j,a} V b d}

def doubleConjugation (A : CollarWithReflections V b d) : A ⟶ A.conjugate.conjugate :=
    eqToHom A.conjugate_twice.symm

def doubleDualIso (A : CollarWithReflections V b d) : A ⟶ A.reversed.reversed := eqToHom A.reversed_twice.symm

theorem doubleConjugation_apply (A : CollarWithReflections V b d) (x : A.collar.Total) :
    A.doubleConjugation.map x = x :=
  congrArg (fun f : A.collar.Total ≃ₜ A.collar.Total => f x) A.doubleConjugation_map

theorem doubleDualIso_apply (A : CollarWithReflections V b d) (x : A.collar.Total) :
    A.doubleDualIso.map x = x :=
  congrArg (fun f : A.collar.Total ≃ₜ A.collar.Total => f x) A.doubleDualIso_map

theorem hom_ext_heq {f g : A ⟶ B} (h : ∀ x, HEq (f.map x) (g.map x)) : f = g :=
  hom_ext fun x => eq_of_heq (h x)

theorem transport_effect (h : A = B) (x : A.collar.Total) :
    HEq ((eqToHom h : A ⟶ B).map x) x := by
  cases h
  exact HEq.rfl

theorem compose_effect (f : A ⟶ B) (g : B ⟶ C) (x : A.collar.Total)
    {P : Type (max m r)} {z : P} (h : HEq (g.map (f.map x)) z) : HEq ((f ≫ g).map x) z := h

theorem reflect_effect (A : CollarWithReflections V b d) (x : A.collar.Total) :
    HEq (A.hermitian.map x) (d.reflection A.collar x) := HEq.rfl

theorem reverseArrowOfTime_effect (f : A ⟶ B) (x : A.collar.Total) :
    HEq (((reverseArrowOfTime d).map f).map x) (f.map x) := HEq.rfl

theorem eq_of_effect (f : A ⟶ B) (h : A = B)
    (r : ∀ x, HEq (f.map x) x) : f = eqToHom h := by
  cases h
  exact hom_ext fun x => eq_of_heq (r x)

theorem comp_of_effect (f : A ⟶ B) (p : A ⟶ A) (h : A = B)
    (r : ∀ x, HEq (f.map x) (p.map x)) : f = p ≫ eqToHom h := by
  cases h
  rw [eqToHom_refl, Category.comp_id]
  exact hom_ext fun x => eq_of_heq (r x)

theorem reflect_twice (A : CollarWithReflections V b d) (x : A.collar.Total) :
    HEq ((A.hermitian ≫ A.conjugate.reversed.hermitian).map x) x := by
  refine compose_effect A.hermitian A.conjugate.reversed.hermitian x ?_
  refine HEq.trans (reflect_effect A.conjugate.reversed (A.hermitian.map x)) ?_
  exact heq_of_eq (A.collar.tube.reflect_both_eq_id A.collar.base A.collar.hb d.vec d.unit d.rank
    A.collar.unitDet A.collar.unitNormal x)

theorem reflect_dual (A : CollarWithReflections V b d) (x : A.collar.Total) :
    HEq ((A.hermitian ≫ (reverseArrowOfTime d).map A.conjugate.hermitian).map x) (A.twist.map x) := by
  refine compose_effect A.hermitian ((reverseArrowOfTime d).map A.conjugate.hermitian) x ?_
  refine HEq.trans (reverseArrowOfTime_effect A.conjugate.hermitian (A.hermitian.map x)) ?_
  refine HEq.trans (reflect_effect A.conjugate (A.hermitian.map x)) ?_
  exact heq_of_eq ((A.collar.tube.reflect_conjugate_eq_deck A.collar.base A.collar.hb
      d.vec d.unit d.rank A.collar.unitDet A.collar.unitNormal x).trans (twist_apply (X := A.collar) x).symm)

theorem hermitian_pair (A : CollarWithReflections V b d) :
    A.hermitian ≫ A.conjugate.reversed.hermitian =
      A.doubleConjugation ≫ A.conjugate.conjugate.doubleDualIso := by
  unfold doubleConjugation doubleDualIso
  rw [eqToHom_trans]
  exact eq_of_effect _ _ (A.reflect_twice)

theorem hermitian_dual (A : CollarWithReflections V b d) :
    A.hermitian ≫ (reverseArrowOfTime d).map A.conjugate.hermitian =
      A.twist ≫ A.doubleConjugation ≫ A.conjugate.conjugate.doubleDualIso := by
  unfold doubleConjugation doubleDualIso
  rw [eqToHom_trans]
  exact comp_of_effect _ _ _ (A.reflect_dual)

theorem cancel_doubleDualIso (f : A ⟶ B) (g : A ⟶ B.reversed.reversed)
    (h : g = f ≫ B.doubleDualIso) : g ≫ eqToHom B.reversed_twice = f := by
  rw [h, Category.assoc, doubleDualIso, eqToHom_trans]
  exact Category.comp_id _

def doubleRho (A : CollarWithReflections V b d) : A ⟶ A.conjugate.conjugate :=
  (A.hermitian ≫ A.conjugate.reversed.hermitian) ≫ eqToHom A.conjugate.conjugate.reversed_twice

def inverseDualCompRho (A : CollarWithReflections V b d) : A ⟶ A.conjugate.conjugate :=
  (A.hermitian ≫ (reverseArrowOfTime d).map A.conjugate.hermitian) ≫ eqToHom A.conjugate.conjugate.reversed_twice

theorem doubleRho_eq_id (A : CollarWithReflections V b d) : A.doubleRho = A.doubleConjugation := by
  exact cancel_doubleDualIso A.doubleConjugation _ A.hermitian_pair

theorem inverseDualCompRho_eq_twist (A : CollarWithReflections V b d) :
    A.inverseDualCompRho = A.twist ≫ A.doubleConjugation := by
  exact cancel_doubleDualIso _ _ (A.hermitian_dual.trans (Category.assoc _ _ _).symm)

theorem inverseDualCompRho_eq_comp_doubleRho_iff (A : CollarWithReflections V b d) (p : A ⟶ A) :
    A.inverseDualCompRho = p ≫ A.doubleRho ↔ p = A.twist := by
  rw [inverseDualCompRho_eq_twist, doubleRho_eq_id, cancel_mono, eq_comm]

theorem twist_inverseDualCompRho (A : CollarWithReflections V b d) :
    A.twist ≫ A.inverseDualCompRho = A.doubleConjugation := by
  rw [inverseDualCompRho_eq_twist, ← Category.assoc, twist_square, Category.id_comp]

theorem hermitianIso_dual (A : CollarWithReflections V b d) :
    (hermitianIso d).hom.app A ≫ (reverseArrowOfTime d).map ((hermitianIso d).hom.app ((bar d).obj A)) =
      (twistIso d).hom.app A ≫ eqToHom (Functor.congr_obj (bar_involutive d) A).symm ≫
        eqToHom (Functor.congr_obj (reverseArrowOfTime_involutive d) ((bar d).obj ((bar d).obj A))).symm :=
  A.hermitian_dual

end Wormholes.PinPlus.PinC.CollarWithReflections
