module

public import Wormholes.PinCCoverRhoIdentities

/-!
# Conjugation and reversal of the arrow of time on a Pinᶜ collar

In these coordinates conjugation replaces the orientation o by −o.
Reversing the arrow of time replaces the unit normal n by −n.
For the conjugate dual both signs change. The bundle, coframes,
connection and charts stay fixed. Applying either operation to
both ends of an isomorphism preserves its underlying bundle map.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b}

def withOppositeOrientation (X : Collar V L b) : Collar V L b :=
  {X with unitDet := X.unitDet.opposite}

def withOppositeNormal (X : Collar V L b) : Collar V L b :=
  { X with
    unitNormal := X.unitNormal.opposite
    timeNormal := X.tube.timeNormal_opposite X.unitNormal X.timeNormal }

def conjugateDual (X : Collar V L b) : Collar V L b := X.withOppositeOrientation.withOppositeNormal

theorem withOppositeOrientation_twice (X : Collar V L b) : X.withOppositeOrientation.withOppositeOrientation =
    X := by
  exact congrArg (fun o => {X with unitDet := o}) X.unitDet.opposite_twice

theorem withOppositeNormal_twice (X : Collar V L b) : X.withOppositeNormal.withOppositeNormal = X := by
  let P := X.tube.TimeNormal (smoothModel := X.model)
  let n : Subtype P := ⟨X.unitNormal,X.timeNormal⟩
  let n' : Subtype P := ⟨X.unitNormal.opposite.opposite,X.withOppositeNormal.withOppositeNormal.timeNormal⟩
  have h : n' = n := Subtype.ext X.unitNormal.opposite_twice
  exact congrArg (fun a : Subtype P => {X with unitNormal := a.val, timeNormal := a.property}) h

theorem conjugate_reverseArrowOfTime (X : Collar V L b) : X.withOppositeOrientation.withOppositeNormal =
    X.withOppositeNormal.withOppositeOrientation := rfl

theorem conjugateDual_twice (X : Collar V L b) : X.conjugateDual.conjugateDual = X := by
  unfold conjugateDual
  rw [conjugate_reverseArrowOfTime X, withOppositeOrientation_twice, withOppositeNormal_twice]

theorem coverWithNormal_conjugate (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
    (X : Collar V L b) : coverWithNormal unitVector X.withOppositeOrientation =
      (coverWithNormal unitVector X).conjugate :=
  (orientedCover_bar X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet X.unitNormal).symm

theorem coverWithNormal_reverseArrowOfTime (unitVector : L) (X : Collar V L b) :
    coverWithNormal unitVector X.withOppositeNormal = (coverWithNormal unitVector X).reversed :=
  (orientedCover_reverseArrowOfTime X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector X.unitDet X.unitNormal).symm

theorem coverWithNormal_conjugateDual (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
    (X : Collar V L b) : coverWithNormal unitVector X.conjugateDual =
      (coverWithNormal unitVector X).conjugate.reversed :=
  (orientedCover_both X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet X.unitNormal).symm

def conjugateIso (p : X ⟶ Y) : X.withOppositeOrientation ⟶ Y.withOppositeOrientation where
  map := p.map
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    exact ⟨f,d,hf,d.orientation_opposite X.unitDet Y.unitDet ho,hn,hd⟩

def reverseArrowOfTimeIso (p : X ⟶ Y) : X.withOppositeNormal ⟶ Y.withOppositeNormal where
  map := p.map
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    exact ⟨f,d,hf,ho,d.normal_opposite X.unitNormal Y.unitNormal hn,hd⟩

def conjugateDualIso (p : X ⟶ Y) : X.conjugateDual ⟶ Y.conjugateDual := reverseArrowOfTimeIso (conjugateIso p)

def toConjugateDual (p : X.conjugateDual ⟶ Y) : X ⟶ Y.conjugateDual where
  map := p.map
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    refine ⟨f,d,hf,?_,?_,hd⟩
    · intro i j x hx hy
      have h := ho i j x hx hy
      change LinearMap.det _ • (-X.unitDet.coord i x) = Y.unitDet.coord j (f x) at h
      rw [smul_neg] at h
      exact neg_eq_iff_eq_neg.mp h
    · intro i j x hx hy
      have h := hn i j x hx hy
      change frame V _ (-X.unitNormal.coord i x) = Y.unitNormal.coord j (f x) at h
      rw [map_neg] at h
      exact neg_eq_iff_eq_neg.mp h

def fromConjugateDual (p : X ⟶ Y.conjugateDual) : X.conjugateDual ⟶ Y where
  map := p.map
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    refine ⟨f,d,hf,?_,?_,hd⟩
    · intro i j x hx hy
      change LinearMap.det _ • (-X.unitDet.coord i x) = Y.unitDet.coord j (f x)
      rw [smul_neg]
      exact neg_eq_iff_eq_neg.mpr (ho i j x hx hy)
    · intro i j x hx hy
      change frame V _ (-X.unitNormal.coord i x) = Y.unitNormal.coord j (f x)
      rw [map_neg]
      exact neg_eq_iff_eq_neg.mpr (hn i j x hx hy)

def doubleConjugateDualIso (X : Collar V L b) : X.conjugateDual.conjugateDual ⟶ X :=
  fromConjugateDual (X := X.conjugateDual) (Y := X) (𝟙 X.conjugateDual)

def ofConjugateDualIso (p : X.conjugateDual ⟶ Y.conjugateDual) : X ⟶ Y :=
  toConjugateDual p ≫ doubleConjugateDualIso Y

end Wormholes.PinPlus.PinC.Collar
