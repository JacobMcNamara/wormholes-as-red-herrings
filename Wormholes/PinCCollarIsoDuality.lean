module

public import Wormholes.PinCCollarWithReflections
public import Wormholes.PinCCollarIsoConjugation

/-!
# Conjugation and reversal of the arrow of time on Pinᶜ collars

On isomorphisms f the second functor acts by (f^∨)⁻¹. Both functors
leave the underlying map of total spaces fixed. They are involutive
and commute. The Hermitian structure is natural for this groupoid,
which includes changes of coordinates reversing the time coordinate.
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


def bar (d : Axis L) : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ CollarWithReflections V b d where
  obj := conjugate
  map := CollarIso.bar
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

def reverseArrowOfTime (d : Axis L) : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ CollarWithReflections V b d where
  obj := reversed
  map := CollarIso.reverseArrowOfTime
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

theorem bar_map (f : A ⟶ B) (x : A.collar.Total) : ((bar d).map f).map x = f.map x := rfl

theorem reverseArrowOfTime_map (f : A ⟶ B) (x : A.collar.Total) : ((reverseArrowOfTime d).map f).map x = f.map x := rfl

theorem eqToHom_map_heq (h : A = B) :
    HEq (CollarIso.map (eqToHom h : A ⟶ B)) (Homeomorph.refl A.collar.Total) := by
  cases h
  exact heq_of_eq (Homeomorph.ext fun _ => rfl)

theorem conjugate_twice_map (A : CollarWithReflections V b d) :
    CollarIso.map (eqToHom A.conjugate_twice : A.conjugate.conjugate ⟶ A) =
      Homeomorph.refl A.collar.Total :=
  eq_of_heq (eqToHom_map_heq A.conjugate_twice)

theorem reversed_twice_map (A : CollarWithReflections V b d) :
    CollarIso.map (eqToHom A.reversed_twice : A.reversed.reversed ⟶ A) =
      Homeomorph.refl A.collar.Total :=
  eq_of_heq (eqToHom_map_heq A.reversed_twice)

theorem doubleConjugation_map (A : CollarWithReflections V b d) :
    CollarIso.map (eqToHom A.conjugate_twice.symm : A ⟶ A.conjugate.conjugate) =
      Homeomorph.refl A.collar.Total :=
  eq_of_heq (eqToHom_map_heq A.conjugate_twice.symm)

theorem doubleDualIso_map (A : CollarWithReflections V b d) :
    CollarIso.map (eqToHom A.reversed_twice.symm : A ⟶ A.reversed.reversed) =
      Homeomorph.refl A.collar.Total :=
  eq_of_heq (eqToHom_map_heq A.reversed_twice.symm)

set_option maxHeartbeats 500000 in
theorem bar_involutive (d : Axis L) :
    bar.{r,l,u,v,m,j,a} (V := V) (b := b) d ⋙ bar d = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := bar d ⋙ bar d) (G := 𝟭 _) (fun A => A.conjugate_twice) ?_
  intro A B f
  apply hom_ext
  intro x
  exact ((congrArg (fun k : B.collar.Total ≃ₜ B.collar.Total =>
      k (f.map ((eqToHom A.conjugate_twice : A.conjugate.conjugate ⟶ A).map x)))
      (doubleConjugation_map B)).trans (congrArg (fun k : A.collar.Total ≃ₜ A.collar.Total =>
        f.map (k x)) (conjugate_twice_map A))).symm

set_option maxHeartbeats 500000 in
theorem reverseArrowOfTime_involutive (d : Axis L) :
    reverseArrowOfTime.{r,l,u,v,m,j,a} (V := V) (b := b) d ⋙ reverseArrowOfTime d = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := reverseArrowOfTime d ⋙ reverseArrowOfTime d) (G := 𝟭 _) (fun A => A.reversed_twice) ?_
  intro A B f
  apply hom_ext
  intro x
  exact ((congrArg (fun k : B.collar.Total ≃ₜ B.collar.Total =>
      k (f.map ((eqToHom A.reversed_twice : A.reversed.reversed ⟶ A).map x)))
      (doubleDualIso_map B)).trans (congrArg (fun k : A.collar.Total ≃ₜ A.collar.Total =>
        f.map (k x)) (reversed_twice_map A))).symm

theorem bar_reverseArrowOfTime (d : Axis L) :
    bar.{r,l,u,v,m,j,a} (V := V) (b := b) d ⋙ reverseArrowOfTime d = reverseArrowOfTime d ⋙ bar d := by
  refine CategoryTheory.Functor.ext (F := bar d ⋙ reverseArrowOfTime d) (G := reverseArrowOfTime d ⋙ bar d) (fun A => A.commute) ?_
  intro A B f
  apply hom_ext
  intro x
  rfl

theorem hermitian_natural (f : A ⟶ B) :
    f ≫ hermitian B = hermitian A ≫ (reverseArrowOfTime d).map ((bar d).map f) :=
  hom_ext fun x => (CollarIso.reflection_natural f x).symm

def hermitianIso (d : Axis L) :
    𝟭 (CollarWithReflections.{r,l,u,v,m,j,a} V b d) ≅ bar d ⋙ reverseArrowOfTime d :=
  NatIso.ofComponents (fun A => ⟨A.hermitian,Groupoid.inv A.hermitian,
    Groupoid.comp_inv A.hermitian,Groupoid.inv_comp A.hermitian⟩) (fun f => hermitian_natural f)

theorem twist_natural (f : A ⟶ B) :
    f ≫ twist B = twist A ≫ f :=
  hom_ext fun x => (CollarIso.deck_natural f x).symm

def twistIso (d : Axis L) :
    𝟭 (CollarWithReflections.{r,l,u,v,m,j,a} V b d) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ⟨twist A,twist A,twist_square A,twist_square A⟩)
    (fun f => twist_natural f)

end Wormholes.PinPlus.PinC.CollarWithReflections
