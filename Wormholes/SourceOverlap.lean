module

public import Wormholes.SourceCompatibleLocalMaps
public import Wormholes.SourceCartesian

/-!
# Comparing local 𝓧-structures by pullback to common domains

For a fixed base map into another chart, transport of the whole source
map is uniquely determined. The relation can distinguish different lifts
of the identity. Stability refers to arbitrary maps of test objects.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S}

abbrev piece (x : ∀ i, F.obj (.mk (op (X i)))) (i : I) : F.CoGrothendieck :=
  .mk (X i) (x i)

structure Overlap (f : ∀ i, X i ⟶ S) (x : ∀ i, F.obj (.mk (op (X i)))) where
  rel : ∀ {Y : F.CoGrothendieck} (i j : I),
    (Y ⟶ piece (F := F) x i) → (Y ⟶ piece (F := F) x j) → Prop
  base : ∀ {Y : F.CoGrothendieck} {i j} {a : Y ⟶ piece (F := F) x i}
    {b : Y ⟶ piece (F := F) x j}, rel i j a b → a.base ≫ f i = b.base ≫ f j
  exists_lift : ∀ {Y : F.CoGrothendieck} (i j) (a : Y ⟶ piece (F := F) x i)
    (q : Y.base ⟶ X j), a.base ≫ f i = q ≫ f j →
      ∃! b : Y ⟶ piece (F := F) x j, b.base = q ∧ rel i j a b
  refl : ∀ {Y : F.CoGrothendieck} (i) (a : Y ⟶ piece (F := F) x i), rel i i a a
  trans : ∀ {Y : F.CoGrothendieck} {i j k} {a : Y ⟶ piece (F := F) x i}
    {b : Y ⟶ piece (F := F) x j} {c : Y ⟶ piece (F := F) x k},
    rel i j a b → rel j k b c → rel i k a c
  pre : ∀ {Y Z : F.CoGrothendieck} {i j} {a : Y ⟶ piece (F := F) x i}
    {b : Y ⟶ piece (F := F) x j}, rel i j a b → ∀ g : Z ⟶ Y, rel i j (g ≫ a) (g ≫ b)

variable {x : ∀ i, F.obj (.mk (op (X i)))} (d : Overlap (F := F) f x)
  {Y : F.CoGrothendieck} {i j : I} {a : Y ⟶ piece (F := F) x i}
  {b c : Y ⟶ piece (F := F) x j}

theorem Overlap.unique (h : d.rel i j a b) (k : d.rel i j a c)
    (e : b.base = c.base) : b = c :=
  (d.exists_lift i j a b.base (d.base h)).unique ⟨rfl,h⟩ ⟨e.symm,k⟩

theorem Overlap.symm (h : d.rel i j a b) : d.rel j i b a := by
  obtain ⟨z,⟨hz,hb⟩,_⟩ := d.exists_lift j i b a.base (d.base h).symm
  rwa [d.unique (d.trans h hb) (d.refl i a) hz] at hb

def Overlap.Agrees {T : F.CoGrothendieck}
    (t : ∀ i, piece (F := F) x i ⟶ T) : Prop :=
  ∀ {Y : F.CoGrothendieck} (i j : I) (a : Y ⟶ piece (F := F) x i)
    (b : Y ⟶ piece (F := F) x j), d.rel i j a b → a ≫ t i = b ≫ t j

end Wormholes.Source.Indexed

