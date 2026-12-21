module

public import Wormholes.SpatialBoundary
public import Mathlib.CategoryTheory.NatIso

/-!
# The canonical twist on a finite family of connected pieces

An internal symmetry on each connected piece acts without permuting
the index set. A natural symmetry commutes with every relabeling,
including permutations between isomorphic components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {C : Type u} [Category.{v} C] {A B : Boundary.{w} C}

/-- For a specified permutation, the remaining data are precisely the
isomorphisms of the corresponding components. -/
def relabelFiberEquiv (A B : Boundary.{w} C) (e : A.Index ≃ B.Index) :
    {f : ComponentwiseIso A B // f.indexEquiv = e} ≃ (∀ i, A.piece i ≅ B.piece (e i)) where
  toFun f := f.property ▸ f.val.onPiece
  invFun p := ⟨⟨e, p⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨e', p⟩, he⟩
    change e' = e at he
    subst e'
    rfl
  right_inv _ := rfl

def fixedRelabelEquiv (A : Boundary.{w} C) :
    {f : ComponentwiseIso A A // f.indexEquiv = Equiv.refl _} ≃ (∀ i, A.piece i ≅ A.piece i) :=
  relabelFiberEquiv A A (Equiv.refl _)

private theorem eq_of_piecewise_heq {f g : ComponentwiseIso A B} (he : ∀ i, f.indexEquiv i = g.indexEquiv i)
    (hp : ∀ i, f.onPiece i ≍ g.onPiece i) : f = g := by
  obtain ⟨e, p⟩ := f
  obtain ⟨e', p'⟩ := g
  have he' : e = e' := Equiv.ext he
  subst e'
  have hp' : p = p' := funext fun i => eq_of_heq (hp i)
  subst p'
  rfl

variable (θ : 𝟭 C ≅ 𝟭 C)

def twist (A : Boundary.{w} C) : ComponentwiseIso A A :=
  ⟨Equiv.refl _, fun i => θ.app (A.piece i)⟩

@[simp] theorem twist_indexEquiv (A : Boundary.{w} C) :
    (twist θ A).indexEquiv = Equiv.refl _ := rfl

@[simp] theorem twist_onPiece (A : Boundary.{w} C) (i : A.Index) :
    (twist θ A).onPiece i = θ.app (A.piece i) := rfl

@[simp] theorem fixedRelabelEquiv_twist (A : Boundary.{w} C) :
    fixedRelabelEquiv A ⟨twist θ A, rfl⟩ = fun i => θ.app (A.piece i) := rfl

theorem twist_invol (h : ∀ X, θ.app X ≪≫ θ.app X = Iso.refl X) (A : Boundary.{w} C) :
    comp (twist θ A) (twist θ A) = ident A := by
  refine eq_of_piecewise_heq (fun _ => rfl) ?_
  intro i
  exact heq_of_eq (h (A.piece i))

theorem twist_pair (A B : Boundary.{w} C) :
    twist θ (A.sum B) = pair (twist θ A) (twist θ B) := by
  apply eq_of_piecewise_heq
  · rintro (i | j) <;> rfl
  · rintro (i | j) <;> rfl

theorem twist_natural (f : ComponentwiseIso A B) :
    comp (twist θ B) f = comp f (twist θ A) := by
  refine eq_of_piecewise_heq (fun _ => rfl) ?_
  intro i
  apply heq_of_eq
  exact Iso.ext (θ.hom.naturality (f.onPiece i).hom)

@[simp] theorem twist_empty :
    twist θ (empty.{w} C) = ident (empty.{w} C) :=
  eq_of_piecewise_heq (fun _ => rfl) (fun i => PEmpty.elim i)

end Wormholes.Spatial.Boundary
