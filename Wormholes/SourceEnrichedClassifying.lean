module

public import Wormholes.SourceEnrichedDiagramSheaf
public import Wormholes.SourceEnrichedSmooth
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# The simplicial classifying presheaf

In a groupoid a string of `n` composable arrows extends uniquely to
a diagram on the codiscrete category on its `n+1` vertices. Use this
form of the nerve, taking the diagonal in the two simplicial directions.
No components or isomorphisms have been quotiented out. Each level of
the classifying presheaf of a smooth presentation is a sheaf.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite Wormholes.Spatial.Germ
open scoped Simplicial

universe u v u' v'

namespace Diagonal

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}}

/-- The full diagram of arrows between a family of vertices. -/
abbrev Shape (n : SimplexCategoryᵒᵖ) := Codiscrete (Fin (n.unop.len + 1))

abbrev reindex {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) : Shape n ⥤ Shape m :=
  Codiscrete.functorOfFun a.unop.toOrderHom

/-- Diagonal of the nerves of the groupoids of simplices. -/
def nerve (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) : SSet.{max u v} where
  obj n := Shape n ⥤ P.obj n
  map a := ↾fun s => reindex a ⋙ s ⋙ (P.map a).toFunctor
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    change reindex (𝟙 n) ⋙ s ⋙ (P.map (𝟙 n)).toFunctor = s
    rw [P.map_id]
    rfl
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro s
    change reindex (a ≫ b) ⋙ s ⋙ (P.map (a ≫ b)).toFunctor =
      reindex b ⋙ (reindex a ⋙ s ⋙ (P.map a).toFunctor) ⋙ (P.map b).toFunctor
    rw [P.map_comp]
    rfl

def map (η : P ⟶ Q) : nerve P ⟶ nerve Q where
  app n := ↾fun s => s ⋙ (η.app n).toFunctor
  naturality {m n} a := by
    apply ConcreteCategory.hom_ext
    intro s
    change reindex a ⋙ s ⋙ (P.map a ≫ η.app n).toFunctor =
      reindex a ⋙ s ⋙ (η.app m ≫ Q.map a).toFunctor
    rw [η.naturality]

def functor : (SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) ⥤ SSet.{max u v} where
  obj := nerve
  map := map
  map_id _ := rfl
  map_comp _ _ := rfl

end Diagonal

namespace EnrichedDiagram

variable {C : Type u} [Category.{v} C] (D : EnrichedDiagram.{u,v,u',v'} C)

/-- The classifying space over each site object. -/
def classifying : Cᵒᵖ ⥤ SSet.{max v' u'} := D.value.flip ⋙ Diagonal.functor

theorem classifying_level (n : SimplexCategoryᵒᵖ) :
    D.classifying ⋙ (evaluation _ _).obj n =
      Split.diagrams (D.value.obj n) (Diagonal.Shape n) := rfl

end EnrichedDiagram

namespace SmoothPresentation

universe h

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)

/-- All levels, with their actual arrows and vertices, satisfy strict gluing. -/
theorem classifying_level_isSheaf (n : SimplexCategoryᵒᵖ) :
    Presheaf.IsSheaf (Spacetime.site smoothModel) (A.diagram.classifying ⋙ (evaluation _ _).obj n) := by
  rw [A.diagram.classifying_level]
  exact Split.diagrams_isSheaf (A.objects_isSheaf n)

end SmoothPresentation
end Wormholes.Source
