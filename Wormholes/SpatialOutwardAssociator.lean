module

public import Wormholes.SpatialOutwardAssocMap
public import Wormholes.SpatialOutwardAssocFunctor

/-!
# Associativity of disjoint union of bordisms

The associator on regions must restrict to the associator on
their boundaries. After identifying the incoming components by
partial duality, this gives the associativity equation for bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired assoc)

universe w u v r z
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {A B X Y U V : Boundary.{w} Component}

private theorem pair_left (f : A ⟶ B) (g : B ⟶ X) (j : U ⟶ V) :
    paired (f ≫ g) j = paired f j ≫ paired g (𝟙 V) := by
  rw [Boundary.pair_comp, Category.comp_id]

private theorem pair_right (j : U ⟶ V) (f : A ⟶ B) (g : B ⟶ X) :
    paired j (f ≫ g) = paired j f ≫ paired (𝟙 V) g := by
  rw [Boundary.pair_comp, Category.comp_id]

namespace Union

variable (unionData : Union boundaryFunctor)

/-- The associator for disjoint union of regions induces the
associator on the boundary. -/
def Associative : Prop :=
  ∀ P Q S, ∃ α : unionData.join (unionData.join P Q) S ⟶ unionData.join P (unionData.join Q S),
    paired (unionData.compare P Q) (𝟙 (boundaryFunctor.obj S)) ≫ unionData.compare (unionData.join P Q) S ≫
      boundaryFunctor.map α =
      (assoc (boundaryFunctor.obj P) (boundaryFunctor.obj Q) (boundaryFunctor.obj S) : _ ⟶ _) ≫
        paired (𝟙 (boundaryFunctor.obj P)) (unionData.compare Q S) ≫ unionData.compare P (unionData.join Q S)

theorem pair_assoc (h : unionData.Associative) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) (z : OutgoingIsoClass boundaryFunctor X) :
    relabelBoundary (assoc A B X) (unionData.pair (unionData.pair x y) z) = unionData.pair x
      (unionData.pair y z) := by
  obtain ⟨P, i, rfl⟩ := presentation x
  obtain ⟨Q, j, rfl⟩ := presentation y
  obtain ⟨S, k, rfl⟩ := presentation z
  obtain ⟨α, hα⟩ := h P Q S
  rw [pair_present, pair_present, relabelBoundary_present, pair_present, pair_present, present_eq]
  refine ⟨α, ?_⟩
  rw [pair_left, pair_right]
  simp only [Category.assoc]
  rw [hα, ← Category.assoc (paired (paired i j) k), assoc_paired, Category.assoc,
    ← Category.assoc (inv _), IsIso.inv_hom_id, Category.id_comp]

theorem pair_relabelBoundary_left (u : A ⟶ X) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    unionData.pair (relabelBoundary u x) y = relabelBoundary (paired u (𝟙 B)) (unionData.pair x y) := by
  simpa only [relabelBoundary_id] using unionData.pair_relabelBoundary u (𝟙 B) x y

theorem pair_relabelBoundary_right (u : B ⟶ Y) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    unionData.pair x (relabelBoundary u y) = relabelBoundary (paired (𝟙 A) u) (unionData.pair x y) := by
  simpa only [relabelBoundary_id] using unionData.pair_relabelBoundary (𝟙 A) u x y

end Union

variable (hermitianData : Boundary.HermitianData Component)

local notation "d" => hermitianData.dual

private def dualSum (A X : Boundary.{w} Component) : (d A).sum (d X) ⟶ d (A.sum X) :=
  eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A X).symm

local notation "μ" => dualSum hermitianData

private theorem shuffle_eq (A B X Y : Boundary.{w} Component) :
    shuffle hermitianData A B X Y =
      swapMiddle B (d A) Y (d X) ≫ paired (𝟙 (B.sum Y)) (μ A X) := rfl

private theorem shuffle_left (A B X Y U V : Boundary.{w} Component) :
    paired (shuffle hermitianData A B X Y) (𝟙 (V.sum (d U))) ≫
      shuffle hermitianData (A.sum X) (B.sum Y) U V =
    paired (swapMiddle B (d A) Y (d X)) (𝟙 (V.sum (d U))) ≫
      swapMiddle (B.sum Y) ((d A).sum (d X)) V (d U) ≫
        paired (𝟙 ((B.sum Y).sum V)) (paired (μ A X) (𝟙 (d U)) ≫ μ (A.sum X) U) := by
  have hm := swapMiddle_natural (𝟙 (B.sum Y)) (μ A X) (𝟙 V) (𝟙 (d U))
  simp only [paired, Boundary.pair_id] at hm
  rw [shuffle_eq, shuffle_eq, pair_left, Category.assoc,
    ← Category.assoc (paired (paired _ _) _), hm, Category.assoc,
    Boundary.pair_trans, Category.comp_id]

private theorem shuffle_right (A B X Y U V : Boundary.{w} Component) :
    paired (𝟙 (B.sum (d A))) (shuffle hermitianData X Y U V) ≫
      shuffle hermitianData A B (X.sum U) (Y.sum V) =
    paired (𝟙 (B.sum (d A))) (swapMiddle Y (d X) V (d U)) ≫
      swapMiddle B (d A) (Y.sum V) ((d X).sum (d U)) ≫
        paired (𝟙 (B.sum (Y.sum V))) (paired (𝟙 (d A)) (μ X U) ≫ μ A (X.sum U)) := by
  have hm := swapMiddle_natural (𝟙 B) (𝟙 (d A)) (𝟙 (Y.sum V)) (μ X U)
  simp only [paired, Boundary.pair_id] at hm
  rw [shuffle_eq, shuffle_eq, pair_right, Category.assoc,
    ← Category.assoc (paired _ (paired _ _)), hm, Category.assoc,
    Boundary.pair_trans, Category.comp_id]

theorem shuffle_assoc (A B X Y U V : Boundary.{w} Component) :
    paired (shuffle hermitianData A B X Y) (𝟙 (V.sum (d U))) ≫
      shuffle hermitianData (A.sum X) (B.sum Y) U V ≫ paired (assoc B Y V) (hermitianData.inverseDualIso
        (assoc A X U)) =
    (assoc (B.sum (d A)) (Y.sum (d X)) (V.sum (d U)) : _ ⟶ _) ≫
      paired (𝟙 (B.sum (d A))) (shuffle hermitianData X Y U V) ≫ shuffle hermitianData A B (X.sum U)
        (Y.sum V) := by
  have hd : paired (μ A X) (𝟙 (d U)) ≫ μ (A.sum X) U ≫ hermitianData.inverseDualIso (assoc A X U) =
      (assoc (d A) (d X) (d U) : _ ⟶ _) ≫ paired (𝟙 (d A)) (μ X U) ≫ μ A (X.sum U) :=
    Boundary.map_assoc hermitianData.reverseArrowOfTime A X U
  have he := congrArg (fun f => f ≫
    paired (𝟙 (B.sum (Y.sum V))) (paired (𝟙 (d A)) (μ X U) ≫ μ A (X.sum U)))
    (swapMiddle_assoc B (d A) Y (d X) V (d U))
  rw [← Category.assoc, shuffle_left, shuffle_right]
  simp only [Category.assoc] at he ⊢
  rw [Boundary.pair_comp, Category.comp_id] at he
  rw [Boundary.pair_comp, Category.id_comp, Category.assoc, hd]
  exact he

namespace Union

variable (unionData : Union boundaryFunctor) (hermitianData : Boundary.HermitianData Component)

theorem tensor_assoc (h : unionData.Associative)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) (g : BordismIsoClass boundaryFunctor hermitianData
      X Y) (a : BordismIsoClass boundaryFunctor hermitianData U V) :
    change hermitianData (assoc A X U) (assoc B Y V) (unionData.tensor hermitianData (unionData.tensor
      hermitianData f g) a) =
      unionData.tensor hermitianData f (unionData.tensor hermitianData g a) := by
  unfold change tensor
  rw [pair_relabelBoundary_left, pair_relabelBoundary_right, ← unionData.pair_assoc h f g a]
  simp only [relabelBoundary_comp, Category.assoc]
  exact congrArg (fun k => relabelBoundary k (unionData.pair (unionData.pair f g) a))
    (shuffle_assoc hermitianData A B X Y U V)

end Union

end Wormholes.Spatial.Germ.Outward
