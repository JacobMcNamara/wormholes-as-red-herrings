module

public import Wormholes.PinCCollarDuality

/-!
# Changes of a collar with time-dependent coframes in both time directions

The two possibilities are distinguished by their actual bundle map.
Equality carries no tag for a time direction on an empty strip. A
reflected change is a lifted time reflection followed by a preserving
change out of the oppositely oriented and cooriented source.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

/-- A unit coordinate on the one-dimensional auxiliary line used
in the stabilized lift. It is held fixed throughout the groupoid. -/
structure Axis (L : Type l) [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  vec : L
  unit : ‖vec‖ = 1
  rank : Module.finrank ℝ L = 1

/-- A Pinᶜ collar considered in the groupoid allowing reflection.
The extra parameter d fixes a coordinate on the auxiliary real line. -/
structure CollarWithReflections (V : Type r) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (b : ℝ)
    {L : Type l} [NormedAddCommGroup L] [InnerProductSpace ℝ L] (d : Axis L) where
  collar : Collar.{r,l,u,v,m,j,a} V L b

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}

def Axis.reflection (d : Axis L) (X : Collar V L b) : X.Total ≃ₜ X.Total :=
  reflect d.vec d.unit d.rank X

theorem Axis.natural (d : Axis L) (p : X ⟶ Y) (x : X.Total) :
    p.map (d.reflection X x) = d.reflection Y (p.map x) :=
  reflect_natural d.vec d.unit d.rank p x

theorem Axis.square (d : Axis L) (X : Collar V L b) (x : X.Total) :
    d.reflection X (d.reflection X x) = x :=
  X.tube.reflect_square X.base X.hb d.vec d.unit d.rank X.unitDet X.unitNormal x

theorem Axis.inverse (d : Axis L) (X : Collar V L b) :
    (d.reflection X).symm = d.reflection X :=
  Homeomorph.ext fun x => (d.reflection X).injective
    (((d.reflection X).apply_symm_apply x).trans (d.square X x).symm)

def allowReflections (d : Axis L) (X : Collar.{r,l,u,v,m,j,a} V L b) :
    CollarWithReflections.{r,l,u,v,m,j,a} V b d := ⟨X⟩

/-- An isomorphism either preserves t or factors as reflection
followed by an isomorphism preserving t. Only the map on total spaces
is part of the morphism. The disjunction is a property of that map. -/
structure CollarIso (d : Axis L) (X Y : Collar.{r,l,u,v,m,j,a} V L b) where
  map : X.Total ≃ₜ Y.Total
  valid : (∃ p : X ⟶ Y, p.map = map) ∨
    ∃ p : X.conjugateDual ⟶ Y, (d.reflection X).trans p.map = map

namespace CollarIso

theorem ext {f g : CollarIso d X Y} (h : ∀ x, f.map x = g.map x) : f = g := by
  have he := Homeomorph.ext h
  cases f
  cases g
  congr

def ofTimePreserving (d : Axis L) (p : X ⟶ Y) : CollarIso d X Y := ⟨p.map, Or.inl ⟨p,rfl⟩⟩

def ofReflection (d : Axis L) (p : X.conjugateDual ⟶ Y) : CollarIso d X Y :=
  ⟨(d.reflection X).trans p.map, Or.inr ⟨p,rfl⟩⟩

theorem normalForm (f : CollarIso d X Y) :
    (∃ p : X ⟶ Y, f = ofTimePreserving d p) ∨ (∃ p : X.conjugateDual ⟶ Y, f = ofReflection d p) := by
  rcases f.valid with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact Or.inl ⟨p, ext fun x => congrArg (fun k : X.Total ≃ₜ Y.Total => k x) hp.symm⟩
  · exact Or.inr ⟨p, ext fun x => congrArg (fun k : X.Total ≃ₜ Y.Total => k x) hp.symm⟩

def reflection (d : Axis L) (X : Collar.{r,l,u,v,m,j,a} V L b) :
    CollarIso d X X.conjugateDual := ofReflection d (𝟙 X.conjugateDual)

theorem reflection_map (d : Axis L) (X : Collar.{r,l,u,v,m,j,a} V L b) :
    (reflection d X).map = d.reflection X := Homeomorph.ext fun _ => rfl

end CollarIso

end Wormholes.PinPlus.PinC
