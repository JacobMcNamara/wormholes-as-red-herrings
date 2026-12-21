module

public import Wormholes.SourceCoherentWord

/-!
# Homotopy coherent diagrams of spaces

This is the cubical description of the homotopy coherent nerve.
For every string of arrows, use a cube with one coordinate at each
internal vertex. Its faces compose arrows or compose operations.
Identity arrows give the degeneracies, taking the maximum between
two internal coordinates. No truncation is imposed on the values.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w
variable {C : Type u} [Category.{v} C] {A B D E : C}

abbrev Chain (R : Type) (A B : C) := Word (fun a b : C => a ⟶ b) R A B

def compose (C : Type u) [Category.{v} C] : Product (fun a b : C => a ⟶ b) :=
  fun f g => f ≫ g

/-- All cubical coherences, in all dimensions. Continuity in a cube
is written using arbitrary simultaneous reparametrizations. -/
structure Diagram (C : Type u) [Category.{v} C] where
  obj : C → TopCat.{w}
  run : ∀ {A B : C}, Chain I A B → obj A → obj B
  continuous : ∀ {A B : C} {T : Type} [TopologicalSpace T] (p : Chain C(T, I) A B),
    Continuous (fun z : T × obj A => run (p.eval z.1) z.2)
  cut : ∀ {A B D : C} (p : Chain I A B) (q : Chain I B D) x,
    run (p.link 1 q) x = run q (run p x)
  zero : ∀ {A B D : C} (p : Chain I A B) (q : Chain I B D) x,
    run (p.link 0 q) x = run (p.merge (compose C) q) x
  unit : ∀ {A : C} (x : obj A), run (.one (𝟙 A)) x = x
  left : ∀ {A B : C} (p : Chain I A B) (s : I) x, run (.cons (𝟙 A) s p) x = run p x
  right : ∀ {A B : C} (p : Chain I A B) (s : I) x, run (p.link s (.one (𝟙 B))) x = run p x
  inner : ∀ {A B D : C} (p : Chain I A B) (q : Chain I B D) (s t : I) x,
    run (p.link s (.cons (𝟙 B) t q)) x = run (p.link (max s t) q) x

namespace Diagram

variable (F : Diagram.{u,v,w} C)

/-- Restriction along a single arrow. -/
def map (f : A ⟶ B) : C(F.obj A, F.obj B) where
  toFun := F.run (.one f)
  continuous_toFun := (F.continuous (T := Unit) (.one f)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

/-- A unit comparison, with the identity degeneracy. -/
def identity (A : C) : (F.map (𝟙 A)).Homotopy (.id _) where
  toFun z := z.2
  continuous_toFun := continuous_snd
  map_zero_left x := (F.unit x).symm
  map_one_left _ := rfl

/-- An interval records the composition homotopy. -/
def pair (f : A ⟶ B) (g : B ⟶ D) :
    (F.map (f ≫ g)).Homotopy ((F.map g).comp (F.map f)) where
  toFun z := F.run (.cons f z.1 (.one g)) z.2
  continuous_toFun := F.continuous (.cons f (.id I) (.one g))
  map_zero_left x := F.zero (.one f) (.one g) x
  map_one_left x := F.cut (.one f) (.one g) x

end Diagram
end Wormholes.Source.Coherent
