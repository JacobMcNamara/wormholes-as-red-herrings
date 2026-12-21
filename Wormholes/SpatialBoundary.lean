module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Basic.Finite.Sum

/-!
# Spatial manifolds as finite disjoint unions

Use a finite index set and an object of C at each index. This is
a way to present a spatial manifold by its connected components.
It includes ∅ and makes no choice of an order on the components.
An isomorphism consists of a bijection of indices and an isomorphism
on each component. In particular it can permute isomorphic components
and include automorphisms covering the identity on points.

Which isomorphisms are allowed depends on C. For the germs with an
arrow of time they are 𝓧-isomorphisms. After specifying Hermitian
structures and requiring them to be preserved they are unitary
isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open CategoryTheory
open scoped Classical
universe w u v

variable {C : Type u}

/-- A finite family of connected spatial objects. The index set
may be empty. No action on underlying points is needed. -/
structure Boundary (C : Type u) where
  Index : Type w
  [finite : Finite Index]
  piece : Index → C

namespace Boundary

attribute [instance] finite

def empty (C : Type u) : Boundary.{w} C :=
  { Index := PEmpty
    piece := PEmpty.elim }

def sum (A B : Boundary.{w} C) : Boundary.{w} C :=
  { Index := A.Index ⊕ B.Index
    piece := Sum.elim A.piece B.piece }

variable [Category.{v} C]

/-- An isomorphism of finite disjoint unions includes an isomorphism
in C on every component, together with a bijection of components. -/
structure ComponentwiseIso (A B : Boundary.{w} C) where
  indexEquiv : A.Index ≃ B.Index
  onPiece : ∀ i, A.piece i ≅ B.piece (indexEquiv i)

variable {A B D E : Boundary.{w} C}

def ident (A : Boundary.{w} C) : ComponentwiseIso A A :=
  ⟨Equiv.refl _,fun _ => Iso.refl _⟩

def comp (g : ComponentwiseIso B D) (f : ComponentwiseIso A B) : ComponentwiseIso A D :=
  ⟨f.indexEquiv.trans g.indexEquiv,fun i => f.onPiece i ≪≫ g.onPiece (f.indexEquiv i)⟩

def pair (f : ComponentwiseIso A B) (g : ComponentwiseIso D E) : ComponentwiseIso (A.sum D) (B.sum E) :=
  ⟨Equiv.sumCongr f.indexEquiv g.indexEquiv,fun
    | .inl i => f.onPiece i
    | .inr j => g.onPiece j⟩

def inverse (f : ComponentwiseIso A B) : ComponentwiseIso B A :=
  ⟨f.indexEquiv.symm,fun j => eqToIso (congrArg B.piece (f.indexEquiv.apply_symm_apply j).symm) ≪≫
    (f.onPiece (f.indexEquiv.symm j)).symm⟩

end Boundary

end Wormholes.Spatial
