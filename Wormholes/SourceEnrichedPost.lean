module

public import Wormholes.SourceEnrichedSmooth
public import Wormholes.SourceHigherSum

/-!
# Changing the target of an identification

For a fixed base map f, postcompose each simplex of identifications
over f with a fixed morphism of the total category. The resulting
map on identifications is invertible because the fibers are
groupoids. In `related_post_iff` the two initial base maps must
agree, even when postcomposition would conceal their difference.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite
open scoped Simplicial

namespace Split

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  {i : A ⥤ B} {j : A ⥤ C} {X Y Z : A}

theorem along_post (F : B ⥤ C) (h : j = i ⋙ F) (f : i.obj X ⟶ i.obj Y) (g : Y ⟶ Z) :
    along F h (f ≫ i.map g) = along F h f ≫ j.map g := by
  subst j
  simp [along]

end Split

namespace EnrichedDiagram

universe u v u' v'
variable {C : Type u} [Category.{v} C] (D : EnrichedDiagram.{u,v,u',v'} C)
  {X Y Z : D.Total (op ⦋0⦌)}

/-- Postcomposition by the constant simplex at a fixed morphism of the total category. -/
def post (f : X.base ⟶ Y.base) (g : Y ⟶ Z) :
    D.identifications f ⟶ D.identifications (X := X) (Y := Z) (f ≫ g.base) where
  app n := ↾fun t => ⟨t.val ≫ (D.constant n).map g, by
    change t.val.base ≫ g.base = f ≫ g.base
    exact congrArg (fun k => k ≫ g.base) t.property⟩
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (Split.along_post (D.action a) (D.constant_action a) t.val g).symm

instance post_isIso (f : X.base ⟶ Y.base) (g : Y ⟶ Z) : IsIso (D.post f g) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  have : ∀ S : C, IsGroupoid ((D.value.obj n).toPseudofunctor'.obj (.mk (op S))) :=
    D.groupoids n
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro a b h
    exact Subtype.ext ((factor_base (a.val ≫ (D.constant n).map g)
      ((D.constant n).map g) f (by erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
        a.property])).unique ⟨a.property,rfl⟩ ⟨b.property,(congrArg Subtype.val h).symm⟩)
  · intro t
    obtain ⟨p,⟨hp,he⟩,_⟩ := factor_base t.val ((D.constant n).map g) f t.property.symm
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩

end EnrichedDiagram

namespace SmoothPresentation

open SSet

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)
  {X Y Z : A.stack.XManifold} {p q : X ⟶ Y}

private theorem post_vertex (f : X.base ⟶ Y.base) (hp : p.base = f) (g : Y ⟶ Z) :
    (A.diagram.post f g).app _ (A.diagram.vertices f ⟨p,hp⟩) =
      A.diagram.vertices (X := X) (Y := Z) (f ≫ g.base)
        ⟨p ≫ g,congrArg (fun k => k ≫ g.base) hp⟩ :=
  Subtype.ext ((A.diagram.constant (op ⦋0⦌)).map_comp p g).symm

/-- Composition reflects and preserves homotopies over any fixed base
map. The equality of the original base maps matters if `g` is not mono. -/
theorem related_post_iff (g : Y ⟶ Z) (e : p.base = q.base) :
    A.liftSpaces.Related (p ≫ g) (q ≫ g) ↔ A.liftSpaces.Related p q := by
  have he : (p ≫ g).base = q.base ≫ g.base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,e]
  rw [A.liftSpaces.related_iff (p := p ≫ g) (q := q ≫ g) he rfl,
    A.liftSpaces.related_iff (p := p) (q := q) e rfl]
  have : IsIso (A.diagram.post q.base g) := A.diagram.post_isIso q.base g
  have hi := (isIso_iff_bijective _).mp
    (π₀Functor.map_isIso (A.diagram.post q.base g))
  apply Iff.trans _ hi.injective.eq_iff
  change _ ↔ mapπ₀ (A.diagram.post q.base g) (π₀.mk (A.diagram.vertices q.base ⟨p,e⟩)) =
    mapπ₀ (A.diagram.post q.base g) (π₀.mk (A.diagram.vertices q.base ⟨q,rfl⟩))
  erw [mapπ₀_mk,mapπ₀_mk,A.post_vertex q.base e g,A.post_vertex q.base (p := q) rfl g]
  rfl

end SmoothPresentation
end Wormholes.Source
