module

public import Wormholes.SpatialBoundary
public import Mathlib.Logic.Equiv.Sum

/-!
# Detecting isomorphisms on a finite disjoint union

The underlying map of points may fail to detect an automorphism
of an 𝓧-structure. For each component Aᵢ let X range over objects
of C and consider all isomorphisms X ≅ Aᵢ. A boundary isomorphism
acts on these by postcomposition. Applying it to id_{Aᵢ} for each
i recovers both its permutation and its component maps.

This faithful action is used to check equations between isomorphisms.
It requires no additional structure on the spatial manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open CategoryTheory
open scoped Classical
universe w u v

variable {C : Type u}

namespace Boundary
variable [Category.{v} C] {A B D E : Boundary.{w} C}

/-- An index i, an object X and an isomorphism X ≅ Aᵢ. -/
abbrev ComponentIso (A : Boundary.{w} C) := Σ i : A.Index, Σ X : C, X ≅ A.piece i

def postIso {X Y Z : C} (g : Y ≅ Z) : (X ≅ Y) ≃ (X ≅ Z) where
  toFun f := f ≪≫ g
  invFun f := f ≪≫ g.symm
  left_inv f := by simp
  right_inv f := by simp

def carry (f : ComponentwiseIso A B) : A.ComponentIso ≃ B.ComponentIso :=
  Equiv.sigmaCongr f.indexEquiv (fun i => Equiv.sigmaCongrRight (fun _ => postIso (f.onPiece i)))

@[simp] theorem carry_apply (f : ComponentwiseIso A B) (i : A.Index) (X : C) (p : X ≅ A.piece i) :
    carry f ⟨i,X,p⟩ = ⟨f.indexEquiv i,X,p ≪≫ f.onPiece i⟩ := rfl

def origin (A : Boundary.{w} C) (i : A.Index) : A.ComponentIso :=
  ⟨i,A.piece i,Iso.refl _⟩

@[simp] theorem carry_origin (f : ComponentwiseIso A B) (i : A.Index) :
    carry f (A.origin i) = ⟨f.indexEquiv i,A.piece i,f.onPiece i⟩ := by
  simp [origin]

theorem determined_by_origins {f g : ComponentwiseIso A B}
    (h : ∀ i, carry f (A.origin i) = carry g (A.origin i)) : f = g := by
  simp only [carry_origin] at h
  have he : f.indexEquiv = g.indexEquiv := Equiv.ext fun i => congrArg Sigma.fst (h i)
  cases f with | mk e a =>
    cases g with | mk e' b =>
      cases he
      congr 1
      funext i
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h i)).2)).2

theorem carry_injective : Function.Injective (carry (A := A) (B := B)) := by
  intro f g h
  exact determined_by_origins fun i => congrArg (fun e : A.ComponentIso ≃ B.ComponentIso => e (A.origin i)) h

theorem carry_ident (A : Boundary.{w} C) (x : A.ComponentIso) : carry (ident A) x = x := by
  rcases x with ⟨i,X,p⟩
  simp [ident]

theorem carry_comp (g : ComponentwiseIso B D) (f : ComponentwiseIso A B) (x : A.ComponentIso) :
    carry (comp g f) x = carry g (carry f x) := by
  rcases x with ⟨i,X,p⟩
  simp [comp,Iso.trans_assoc]

def split (A B : Boundary.{w} C) : (A.sum B).ComponentIso ≃ A.ComponentIso ⊕ B.ComponentIso :=
  Equiv.sumSigmaDistrib (fun i : A.Index ⊕ B.Index => Σ X : C, X ≅ (A.sum B).piece i)

theorem carry_pair (f : ComponentwiseIso A B) (g : ComponentwiseIso D E) (z : A.ComponentIso ⊕ D.ComponentIso) :
    carry (pair f g) ((split A D).symm z) =
      (split B E).symm (Sum.map (carry f) (carry g) z) := by
  rcases z with (⟨i,X,p⟩|⟨j,X,p⟩) <;> rfl

end Boundary

end Wormholes.Spatial
