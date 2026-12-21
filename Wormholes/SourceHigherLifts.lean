module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration

/-!
# Components of spaces of lifts

Fix a projection from objects with structure to their underlying objects.
Over a given base map we keep a simplicial set of identifications, with
the actual lifts as vertices. For the extension argument only restriction
in the domain is needed. A Kan fibration of such spaces lets us replace
a lift on a subobject by one in the same connected component.

For smooth sources this describes part of a fibrant presentation. The
existence of such presentations for general higher sheaves is a separate
question.
-/

@[expose] public section

open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace SSet

/-- A fibration over a Kan complex maps each component onto the entire
component of its image. The lift is prescribed at the target of an edge. -/
theorem exists_lift_in_component {X Y : SSet} [KanComplex Y] (q : X ⟶ Y)
    [Fibration q] (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : π₀.mk y = π₀.mk (q.app _ x)) :
    ∃ z : X _⦋0⦌, π₀.mk z = π₀.mk x ∧ q.app _ z = y := by
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ _).mp h
  obtain ⟨g, hg, he⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ q x e.edge e.tgt_eq
  exact ⟨X.δ 1 g, π₀.sound (.mk g rfl hg), by rw [δ_naturality_apply, he, e.src_eq]⟩

end SSet

namespace Wormholes.Source

universe u v w z s
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- A space of lifts over each base map to the underlying object of `Y`.
The indexing category records both the source object and the base map.
Its arrows prescribe precomposition, including changes of source charts. -/
structure SimplicialLifts (P : C ⥤ D) where
  space : ∀ Y : C, (CostructuredArrow P (P.obj Y))ᵒᵖ ⥤ SSet.{s}
  [kan : ∀ (Y : C) (b : CostructuredArrow P (P.obj Y)), ((space Y).obj (op b)).KanComplex]
  vertex : ∀ (Y : C) (b : CostructuredArrow P (P.obj Y)),
    {f : b.left ⟶ Y // P.map f = b.hom} ≃ ((space Y).obj (op b)) _⦋0⦌
  natural : ∀ (Y : C) {a b : CostructuredArrow P (P.obj Y)} (i : a ⟶ b)
      (f : {f : b.left ⟶ Y // P.map f = b.hom}),
    ((space Y).map i.op).app _ (vertex Y b f) =
      vertex Y a ⟨i.left ≫ f.val, by rw [P.map_comp, f.property, CostructuredArrow.w]⟩
  fibrant : ∀ (Y : C) {a b : CostructuredArrow P (P.obj Y)} (i : a ⟶ b),
    Mono (P.map i.left) → Fibration ((space Y).map i.op)

attribute [instance] SimplicialLifts.kan

namespace SimplicialLifts
open SSet
variable {P : C ⥤ D} (S : SimplicialLifts P) {W X Y : C}

/-- Homotopy through lifts of a **fixed** base arrow. -/
def Related (p q : X ⟶ Y) : Prop :=
  ∃ (f : P.obj X ⟶ P.obj Y) (hp : P.map p = f) (hq : P.map q = f),
    π₀.mk (S.vertex Y (.mk f) ⟨p,hp⟩) = π₀.mk (S.vertex Y (.mk f) ⟨q,hq⟩)

variable {S} {p q r : X ⟶ Y}

@[refl] theorem Related.refl (p : X ⟶ Y) : S.Related p p := ⟨_,rfl,rfl,rfl⟩

@[symm] theorem Related.symm (h : S.Related p q) : S.Related q p := by
  obtain ⟨f,hp,hq,e⟩ := h
  exact ⟨f,hq,hp,e.symm⟩

theorem Related.trans (h : S.Related p q) (k : S.Related q r) : S.Related p r := by
  obtain ⟨_,hp,rfl,e⟩ := h
  obtain ⟨_,rfl,hr,d⟩ := k
  exact ⟨_,hp,hr,e.trans d⟩

theorem Related.base (h : S.Related p q) : P.map p = P.map q := by
  obtain ⟨_,hp,hq,_⟩ := h
  exact hp.trans hq.symm

theorem Related.pre (h : S.Related p q) (i : W ⟶ X) : S.Related (i ≫ p) (i ≫ q) := by
  obtain ⟨f,hp,hq,e⟩ := h
  let a := CostructuredArrow.homMk' (CostructuredArrow.mk (S := P) f) i
  have d := congrArg (mapπ₀ ((S.space Y).map a.op)) e
  rw [mapπ₀_mk, mapπ₀_mk, S.natural, S.natural] at d
  exact ⟨P.map i ≫ f, by rw [P.map_comp, hp], by rw [P.map_comp, hq], d⟩

/-- Extend the change of identification over an embedding. The comparison
on the target lies in the identity component over the identity base map. -/
theorem Related.extend (h : S.Related p q) (hp : Mono (P.map p)) :
    ∃ k : Y ⟶ Y, P.map k = 𝟙 _ ∧ S.Related k (𝟙 Y) ∧ p ≫ k = q := by
  obtain ⟨_,rfl,hq,e⟩ := h
  let a : CostructuredArrow P (P.obj Y) := .mk (P.map p)
  let b : CostructuredArrow P (P.obj Y) := .mk (Y := Y) (𝟙 _)
  let i : a ⟶ b := CostructuredArrow.homMk p (Category.comp_id _)
  let u : {f : b.left ⟶ Y // P.map f = b.hom} := ⟨𝟙 Y,P.map_id _⟩
  have hu : ((S.space Y).map i.op).app _ (S.vertex Y b u) =
      S.vertex Y a ⟨p,rfl⟩ := by
    rw [S.natural]
    exact congrArg (S.vertex Y a) (Subtype.ext (Category.comp_id p))
  let _ := S.fibrant Y i hp
  obtain ⟨z,hz,he⟩ := exists_lift_in_component ((S.space Y).map i.op)
    (S.vertex Y b u) (S.vertex Y a ⟨q,hq⟩) (by rw [hu]; exact e.symm)
  obtain ⟨k,rfl⟩ := (S.vertex Y b).surjective z
  rw [S.natural] at he
  exact ⟨k.val,k.property,⟨𝟙 _,k.property,P.map_id _,hz⟩,
    congrArg Subtype.val ((S.vertex Y a).injective he)⟩

end SimplicialLifts
end Wormholes.Source
