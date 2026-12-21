module

public import Wormholes.SpatialBoundaryMap

/-!
# Isomorphisms with a fixed indexing of components

Give an isomorphism at each index of two families with the same
index set. This defines an isomorphism of their disjoint unions
that does not permute the indices.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v u' v'

variable {I : Type w} [Finite I] {Component : Type u} {D : Type u'}

/-- A finite family of pieces with the specified indexing type. -/
def family (X : I → Component) : Boundary.{w} Component := ⟨I, X⟩

variable [Groupoid.{v} Component] [Groupoid.{v'} D]

/-- Apply one arrow to each piece with the identity permutation. -/
def pointwise (X Y : I → Component) (f : ∀ i, X i ⟶ Y i) : ComponentwiseIso (family X) (family Y) :=
  ⟨Equiv.refl I, fun i => (show X i ≅ Y i from asIso (f i))⟩

theorem pointwise_indexEquiv (X Y : I → Component) (f : ∀ i, X i ⟶ Y i) :
    (pointwise X Y f).indexEquiv = Equiv.refl I := rfl

theorem pointwise_onPiece (X Y : I → Component) (f : ∀ i, X i ⟶ Y i) (i : I) :
    (pointwise X Y f).onPiece i = asIso (f i) := rfl

theorem pointwise_eq_iff (X Y : I → Component) (f g : ∀ i, X i ⟶ Y i) :
    pointwise X Y f = pointwise X Y g ↔ ∀ i, f i = g i := by
  constructor
  · intro h i
    have he : (⟨pointwise X Y f, rfl⟩ :
        {r : ComponentwiseIso (family X) (family Y) // r.indexEquiv = Equiv.refl I}) =
        ⟨pointwise X Y g, rfl⟩ := Subtype.ext h
    exact congrArg (fun r => (relabelFiberEquiv (family X) (family Y) (Equiv.refl I) r i).hom) he
  · intro h
    rw [funext h]

theorem pointwise_id (X : I → Component) :
    pointwise X X (fun i => 𝟙 (X i)) = ident (family X) :=
  ComponentwiseIso.ext_onPiece fun _ => Iso.ext rfl

theorem pointwise_comp (X Y Z : I → Component) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    comp (pointwise Y Z g) (pointwise X Y f) = pointwise X Z (fun i => f i ≫ g i) :=
  ComponentwiseIso.ext_onPiece fun _ => Iso.ext rfl

theorem pointwise_trans (X Y Z : I → Component) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    (show family X ⟶ family Y from pointwise X Y f) ≫ pointwise Y Z g =
      pointwise X Z (fun i => f i ≫ g i) :=
  pointwise_comp X Y Z f g

theorem pointwise_eqToHom (X Y : I → Component) (h : ∀ i, X i = Y i) :
    pointwise X Y (fun i => eqToHom (h i)) = eqToHom (congrArg family (funext h)) := by
  have he := funext h
  subst Y
  exact pointwise_id X

theorem map_family (F : Component ⥤ D) (X : I → Component) :
    (map F).obj (family X) = family (F.obj ∘ X) := rfl

theorem map_pointwise (F : Component ⥤ D) (X Y : I → Component) (f : ∀ i, X i ⟶ Y i) :
    (map F).map (pointwise X Y f) =
      pointwise (F.obj ∘ X) (F.obj ∘ Y) (fun i => F.map (f i)) :=
  ComponentwiseIso.ext_onPiece fun _ => Iso.ext rfl

theorem pointwise_twist (X : I → Component) (θ : 𝟭 Component ≅ 𝟭 Component) :
    pointwise X X (fun i => θ.hom.app (X i)) = twist θ (family X) :=
  ComponentwiseIso.ext_onPiece fun _ => Iso.ext rfl

end Wormholes.Spatial.Boundary
