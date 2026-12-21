module

public import Wormholes.SourceCoherentRestriction
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Covering diagrams of open embeddings

Use a poset of patches ordered by refinement. The patches cover and
the common refinements cover pairwise intersections. On the smooth
site every covering sieve admits such a diagram, taking all its opens.
The augmented shape includes the ambient object as a new initial
vertex in the direction of restriction.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

/-- A diagram of subobjects. Strict relations exclude identity
degeneracies in the strings indexing the matching space. -/
structure Patches (S : C) where
  Index : Type b
  step : Index → Index → Prop
  irrefl : ∀ i, ¬ step i i
  trans : ∀ {i j k}, step i j → step j k → step i k
  part : Index → C
  leg : ∀ i, part i ⟶ S
  [mono : ∀ i, Mono (leg i)]
  sub : ∀ {i j}, step i j → (part j ⟶ part i)
  triangle : ∀ {i j} (h : step i j), sub h ≫ leg i = leg j

attribute [instance] Patches.mono

namespace Patches

variable (P : Patches.{u,v,b} S)

def common {W : C} (f : W ⟶ S) (i j : P.Index) : Sieve W where
  arrows Z a := ∃ k, (i = k ∨ P.step i k) ∧ (j = k ∨ P.step j k) ∧
    ∃ u : Z ⟶ P.part k, u ≫ P.leg k = a ≫ f
  downward_closed := by
    rintro Z Y a ⟨k,h,k',u,e⟩ b
    exact ⟨k,h,k',b ≫ u,by rw [Category.assoc,e,Category.assoc]⟩

structure Covers (J : GrothendieckTopology C) : Prop where
  cover : Sieve.ofArrows P.part P.leg ∈ J S
  overlap : ∀ {W} {i j} (g : W ⟶ P.part i) (h : W ⟶ P.part j),
    g ≫ P.leg i = h ≫ P.leg j → P.common (g ≫ P.leg i) i j ∈ J W

def rel : Option P.Index → Option P.Index → Prop
  | _,none => False
  | none,some _ => True
  | some i,some j => P.step i j

theorem comp : Product P.rel := by
  rintro (_|i) (_|j) (_|k) p q
  all_goals first | exact False.elim p | exact False.elim q | exact trivial | exact P.trans p q

def vertex : Option P.Index → Cᵒᵖ
  | none => op S
  | some i => op (P.part i)

def arrow : ∀ {i j : Option P.Index}, P.rel i j → (P.vertex i ⟶ P.vertex j)
  | _,none,h => False.elim h
  | none,some i,_ => (P.leg i).op
  | some _, some _,h => (P.sub h).op

theorem arrow_comp {i j k} (p : P.rel i j) (q : P.rel j k) :
    P.arrow (P.comp p q) = P.arrow p ≫ P.arrow q := by
  cases k with
  | none => exact False.elim q
  | some k =>
    cases j with
    | none => exact False.elim p
    | some j =>
      cases i with
      | none => exact congrArg Quiver.Hom.op (P.triangle q).symm
      | some i =>
        apply Quiver.Hom.unop_inj
        apply (cancel_mono (P.leg i)).mp
        change P.sub (P.comp p q) ≫ P.leg i = (P.sub q ≫ P.sub p) ≫ P.leg i
        erw [Category.assoc,P.triangle,P.triangle,P.triangle]

abbrev Flag (R : Type) (i : P.Index) := Word P.rel R none (some i)
abbrev Tail (R : Type) (i j : P.Index) := Word P.rel R (some i) (some j)

def restrict {i j} {R : Type} (p : Word P.rel R i j) :
    Chain R (P.vertex i) (P.vertex j) :=
  p.map P.vertex (F := fun a b : Cᵒᵖ => a ⟶ b) P.arrow id

end Patches
end Wormholes.Source.Coherent
