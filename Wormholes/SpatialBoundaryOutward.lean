module

public import Wormholes.GermCylinderUnion
public import Wormholes.SpatialComponentIsosMonoidal

/-!
# Isomorphisms of outgoing boundaries

Disjoint union of isomorphisms respects identities and composition.
The symmetry interchanges the summands, and adjoining the empty
boundary on the right is natural.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {A B D E F secondTarget U : Boundary.{w} Component}

theorem pair_ident (A B : Boundary.{w} Component) :
    (show A.sum B ⟶ A.sum B from pair (ident A) (ident B)) = 𝟙 (A.sum B) :=
  pair_id A B

theorem pair_trans (u : A ⟶ B) (v : D ⟶ E) (i : B ⟶ F) (j : E ⟶ secondTarget) :
    (show A.sum D ⟶ B.sum E from pair u v) ≫ (show B.sum E ⟶ F.sum secondTarget from pair i j) =
      pair (u ≫ i) (v ≫ j) :=
  pair_comp u v i j

theorem swap_trans (u : A ⟶ B) (v : D ⟶ E) :
    (show A.sum D ⟶ B.sum E from pair u v) ≫ (show B.sum E ⟶ E.sum B from swap B E) =
      (show A.sum D ⟶ D.sum A from swap A D) ≫ (show D.sum A ⟶ E.sum B from pair v u) := by
  apply carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A D).symm.surjective z
  change carry (comp (swap B E) (pair u v)) _ = carry (comp (pair v u) (swap A D)) _
  rw [carry_comp, carry_comp, carry_pair, carry_swap, carry_swap, carry_pair]
  cases z <;> rfl

theorem swap_square (A B : Boundary.{w} Component) :
    (show A.sum B ⟶ B.sum A from swap A B) ≫ swap B A = 𝟙 (A.sum B) := by
  apply carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A B).symm.surjective z
  change carry (comp (swap B A) (swap A B)) _ = carry (ident _) _
  rw [carry_comp, carry_swap, carry_swap, carry_ident, Sum.swap_swap]

def appendEmpty (h : U = empty Component) (A : Boundary.{w} Component) : A ⟶ A.sum U := by
  subst U
  exact unitR A

theorem appendEmpty_natural (h : U = empty Component) (u : A ⟶ B) :
    appendEmpty h A ≫ pair u (ident U) = u ≫ appendEmpty h B := by
  subst U
  apply carry_injective
  ext z : 1
  change carry (comp (pair u (ident (empty Component))) (unitR A)) z =
    carry (comp (unitR B) u) z
  rw [carry_comp, carry_comp, carry_unitR, carry_pair, carry_unitR]
  rfl

end Wormholes.Spatial.Boundary
