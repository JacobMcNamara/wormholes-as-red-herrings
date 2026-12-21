module

public import Wormholes.SourceDiscreteDescent

/-!
# The intersection diagram as a cover

The pullback object itself covers the common refinements of the
two patches. It is included in the diagram even if the underlying
intersection happens to be empty.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable {F : Diagram.{u,v,w} Cᵒᵖ} {J : GrothendieckTopology C}
  {O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}

variable (sq : IsPullback p q (f false) (f true))

namespace Span

inductive Node : Type b
  | side (i : Bool)
  | both

open Node

def refines : Node.{b} → Node.{b} → Prop
  | side _,both => True
  | _,_ => False

def part (X : Bool → C) (O : C) : Node.{b} → C
  | side i => X i
  | both => O

def leg (f : ∀ i, X i ⟶ S) (p : O ⟶ X false) : ∀ a : Node.{b}, part X O a ⟶ S
  | side i => f i
  | both => p ≫ f false

def edge (p : O ⟶ X false) (q : O ⟶ X true) : ∀ i, O ⟶ X i
  | false => p
  | true => q

def sub (p : O ⟶ X false) (q : O ⟶ X true) :
    ∀ {a b : Node.{b}}, refines a b → (part X O b ⟶ part X O a)
  | side i,both,_ => edge p q i
  | side _,side _,h => False.elim h
  | both,_,h => False.elim h

def patches (_sq : IsPullback p q (f false) (f true)) : Patches.{u,v,b} S where
  Index := Node
  step := refines
  irrefl := by rintro (_|_) <;> exact id
  trans := by
    rintro (_|_) (_|_) (_|_) h e <;> first | exact False.elim h | exact False.elim e
  part := part X O
  leg := leg f p
  mono := by
    rintro (i|_)
    · exact inferInstanceAs (Mono (f i))
    · let _ := _sq.mono_fst_of_mono
      exact inferInstanceAs (Mono (p ≫ f false))
  sub := sub p q
  triangle := by
    rintro (i|_) (j|_) h
    · exact False.elim h
    · cases i
      · rfl
      · exact _sq.w.symm
    · exact False.elim h
    · exact False.elim h

theorem covers (h : Sieve.ofArrows X f ∈ J S) : (patches.{u,v,b} sq).Covers J := by
  let P := patches.{u,v,b} sq
  refine ⟨Patches.of_two P h (fun i => Sieve.ofArrows_mk P.part P.leg (side i)),?_⟩
  rintro W (i|_) (j|_) g k e
  · cases i <;> cases j
    · exact P.common_mem J _ (.inl rfl) (.inl rfl) g rfl
    · exact P.common_mem J both (.inr trivial) (.inr trivial) (sq.lift g k e)
        ((Category.assoc _ p (f false)).symm.trans
          (congrArg (· ≫ f false) (sq.lift_fst g k e)))
    · exact P.common_mem J both (.inr trivial) (.inr trivial) (sq.lift k g e.symm)
        ((Category.assoc _ p (f false)).symm.trans
          ((congrArg (· ≫ f false) (sq.lift_fst k g e.symm)).trans e.symm))
    · exact P.common_mem J _ (.inl rfl) (.inl rfl) g rfl
  · exact P.common_mem J both (.inr trivial) (.inl rfl) k e.symm
  · exact P.common_mem J both (.inl rfl) (.inr trivial) g rfl
  · exact P.common_mem J both (.inl rfl) (.inl rfl) g rfl

end Span
end Wormholes.Source.Coherent
