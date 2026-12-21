module

public import Wormholes.PinCCollarIso
public import Wormholes.PinCReflectionOrientationNormal

/-!
# Conjugation and reversal of the arrow of time on collar isomorphisms

Apply each operation at both ends. The underlying map on total spaces
is unchanged even for an isomorphism covering t ↦ −t.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarIso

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

variable {d : Axis L} {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}


theorem reflectO_back (d : Axis L) (X : Collar V L b) (x : X.Total) :
    (Collar.twist X).map (d.reflection X.withOppositeOrientation x) = d.reflection X x := by
  have h := reflect_withOppositeOrientation d.vec d.unit d.rank X x
  exact (congrArg (Collar.twist X).map h).trans
    (congrArg (fun p : X ⟶ X => p.map (d.reflection X x)) (Collar.twist_square X))

theorem reflectN_back (d : Axis L) (X : Collar V L b) (x : X.Total) :
    (Collar.twist X).map (d.reflection X.withOppositeNormal x) = d.reflection X x := by
  have h := reflect_withOppositeNormal d.vec d.unit d.rank X x
  exact (congrArg (Collar.twist X).map h).trans
    (congrArg (fun p : X ⟶ X => p.map (d.reflection X x)) (Collar.twist_square X))

theorem twistO_eq (X : Collar V L b) (x : X.Total) :
    (Collar.twist X.withOppositeOrientation.conjugateDual).map x = (Collar.twist X).map x :=
  (twist_apply (X := X.withOppositeOrientation.conjugateDual) x).trans (twist_apply (X := X) x).symm

theorem twistN_eq (X : Collar V L b) (x : X.Total) :
    (Collar.twist X.withOppositeNormal.conjugateDual).map x = (Collar.twist X).map x :=
  (twist_apply (X := X.withOppositeNormal.conjugateDual) x).trans (twist_apply (X := X) x).symm

def bar (f : CollarIso d X Y) : CollarIso d X.withOppositeOrientation Y.withOppositeOrientation where
  map := f.map
  valid := by
    rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl ⟨conjugateIso p,rfl⟩
    · refine Or.inr ⟨Collar.twist X.withOppositeOrientation.conjugateDual ≫ conjugateIso p,Homeomorph.ext
        fun x => ?_⟩
      exact congrArg p.map ((twistO_eq X _).trans (reflectO_back d X x))

def reverseArrowOfTime (f : CollarIso d X Y) : CollarIso d X.withOppositeNormal Y.withOppositeNormal where
  map := f.map
  valid := by
    rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl ⟨reverseArrowOfTimeIso p,rfl⟩
    · refine Or.inr ⟨Collar.twist X.withOppositeNormal.conjugateDual ≫ reverseArrowOfTimeIso p,Homeomorph.ext
        fun x => ?_⟩
      exact congrArg p.map ((twistN_eq X _).trans (reflectN_back d X x))

theorem bar_map (f : CollarIso d X Y) (x : X.Total) : f.bar.map x = f.map x := rfl

theorem reverseArrowOfTime_map (f : CollarIso d X Y) (x : X.Total) : f.reverseArrowOfTime.map x = f.map x := rfl

theorem reflection_natural (f : CollarIso d X Y) (x : X.Total) :
    f.map (d.reflection X x) = d.reflection Y (f.map x) := by
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact d.natural p x
  · exact (congrArg p.map (d.square X x)).trans
      ((congrArg p.map (X.tube.reflect_both_eq_id X.base X.hb d.vec d.unit d.rank X.unitDet X.unitNormal
        x).symm).trans
        (d.natural p (d.reflection X x)))

theorem deck_natural (f : CollarIso d X Y) (x : X.Total) :
    f.map ((Collar.twist X).map x) = (Collar.twist Y).map (f.map x) := by
  have h {S T : Collar.{r,l,u,v,m,j,a} V L b} (p : S ⟶ T) (y : S.Total) :
      p.map ((Collar.twist S).map y) = (Collar.twist T).map (p.map y) :=
    congrArg (fun k : S ⟶ T => k.map y) (Collar.twist_natural p).symm
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact h p x
  · exact (congrArg p.map (reflect_twist d.vec d.unit d.rank X x)).trans
      (h p (d.reflection X x))

end Wormholes.PinPlus.PinC.CollarIso
