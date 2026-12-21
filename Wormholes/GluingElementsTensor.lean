module

public import Wormholes.GluingElementsMirror
public import Wormholes.SpatialOutwardAssociator
public import Wormholes.SpatialOutwardConjugateUnion
public import Wormholes.SpatialOutwardTwist
public import Wormholes.SpatialOutwardSwap

/-!
# Disjoint union on the category of elements

A natural, unital, symmetric and associative pairing
F(A) × F(B) → F(A ⊔ B) defines disjoint union. We check compatibility
with conjugation. The twist on A lifts to every (A,x) precisely when
F(θ_A)x = x for all x ∈ F(A).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryFunctor

open CategoryTheory
open Boundary (paired)

universe w u v i

variable {Component : Type u} [Groupoid.{v} Component] {F : Boundary.{w} Component ⥤ Type i}
  {A B : Boundary.{w} Component}

/-- A symmetric lax tensor for the sum of boundaries. -/
structure Tensor (F : Boundary.{w} Component ⥤ Type i) where
  pair : ∀ {A B}, F.obj A → F.obj B → F.obj (A.sum B)
  natural : ∀ {A B X Y} (f : A ⟶ X) (g : B ⟶ Y) (x : F.obj A) (y : F.obj B),
    F.map (paired f g) (pair x y) = pair (F.map f x) (F.map g y)
  empty : F.obj (Boundary.empty Component)
  unit : ∀ {A} (x : F.obj A), F.map (Boundary.unitL A) x = pair empty x
  symm : ∀ {A B} (x : F.obj A) (y : F.obj B), F.map (Boundary.swap A B) (pair x y) = pair y x
  assoc : ∀ {A B X} (x : F.obj A) (y : F.obj B) (z : F.obj X),
    F.map (Boundary.assoc A B X) (pair (pair x y) z) = pair x (pair y z)

namespace Tensor

variable (T : Tensor F)

/-- The disjoint union compares to the sum of its boundaries by the identity. -/
def union : Union (projection F) where
  join P Q := F.elementsMk _ (T.pair P.val Q.val)
  onIso f g := Functor.Elements.homMk (paired f.hom g.hom) (by
    exact (T.natural f.hom g.hom _ _).trans (congrArg₂ T.pair f.map_val g.map_val))
  compare _ _ := 𝟙 _
  natural f g := by rw [Category.comp_id, Category.id_comp]; rfl

theorem pair_outgoingClassEquiv (x : F.obj A) (y : F.obj B) :
    T.union.pair (outgoingClassEquiv F A x) (outgoingClassEquiv F B y) = outgoingClassEquiv F (A.sum B)
      (T.pair x y) := by
  rw [outgoingClassEquiv_apply, outgoingClassEquiv_apply, Union.pair_present]
  simp only [union, Boundary.pair_id, Category.id_comp]
  rfl

theorem symmetric : T.union.Symmetric := by
  intro P Q
  refine ⟨Functor.Elements.homMk (Boundary.swap P.obj Q.obj) (T.symm P.val Q.val), ?_⟩
  simp only [union, Category.id_comp, Category.comp_id]
  rfl

theorem associative : T.union.Associative := by
  intro P Q S
  refine ⟨Functor.Elements.homMk (Boundary.assoc P.obj Q.obj S.obj)
    (T.assoc P.val Q.val S.val), ?_⟩
  simp only [union, Boundary.pair_id, Category.id_comp, Category.comp_id]
  rfl

theorem unit_outgoingClassEquiv (x : OutgoingIsoClass (projection F) A) :
    relabelBoundary (Boundary.unitL A) x = T.union.pair (outgoingClassEquiv F _ T.empty) x := by
  obtain ⟨x,rfl⟩ := (outgoingClassEquiv F A).surjective x
  rw [outgoingClassEquiv_natural, T.pair_outgoingClassEquiv, T.unit]

theorem conjugationDisjointUnion {b : Component ⥤ Component} (ρ : Reflection F (Boundary.map b))
    (h : ∀ {A B} (x : F.obj A) (y : F.obj B),
      F.map (eqToHom (Boundary.map_sum b A B)) (ρ.conj.app _ (T.pair x y)) =
        T.pair (ρ.conj.app A x) (ρ.conj.app B y)) :
    ConjugationDisjointUnion b ρ.regionConjugation T.union := by
  intro P Q
  refine ⟨Functor.Elements.homMk (eqToHom (Boundary.map_sum b P.obj Q.obj))
    (h P.val Q.val), ?_⟩
  let e := eqToHom (Boundary.map_sum b P.obj Q.obj)
  change (Boundary.map b).map (𝟙 (P.obj.sum Q.obj)) ≫ 𝟙 _ ≫ e =
    e ≫ paired (𝟙 ((Boundary.map b).obj P.obj)) (𝟙 ((Boundary.map b).obj Q.obj)) ≫ 𝟙 _
  simp only [(Boundary.map b).map_id, Boundary.pair_id, Category.id_comp, Category.comp_id]

end Tensor

/-- Simultaneous twisting extends precisely when it fixes every element. -/
theorem extends_iff (hermitianData : Boundary.HermitianData Component) :
    TwistExtends (projection F) hermitianData ↔
      ∀ {A} (x : F.obj A), F.map (Boundary.twist hermitianData.twistIso A) x = x := by
  constructor
  · intro h A x
    obtain ⟨f, hf⟩ := h (F.elementsMk A x)
    change f.hom = Boundary.twist hermitianData.twistIso A at hf
    rw [← hf]
    exact f.map_val
  · intro h X
    exact ⟨Functor.Elements.homMk _ (h X.val), rfl⟩

end Wormholes.Spatial.Germ.Outward.BoundaryFunctor
