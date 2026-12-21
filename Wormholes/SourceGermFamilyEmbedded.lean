module

public import Wormholes.SourceGermFamilyBase
public import Wormholes.SourceGermSumPoints
public import Wormholes.SourceGermSplit

/-!
# The component maps into a disjoint union are embeddings with disjoint images
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.BoundaryUnion

open CategoryTheory Set

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {ι : Type w} {D : ι →
    CoorientedGermRep sources} (boundaryUnion : BoundaryUnion D)

local notation "germOf" => Functor.obj (germs sources)

/-- Separate one summand by testing the universal property against its
binary coproduct with the entire family. -/
theorem separate_leg (i : ι) :
    ∃ m : germOf boundaryUnion.apex.germRep ⟶ germOf (sum (D i).germRep boundaryUnion.apex.germRep),
      boundaryUnion.leg i ≫ m = (germSumCone (D i).compact boundaryUnion.apex.compact).leftMap ∧
      ∀ j, j ≠ i → boundaryUnion.leg j ≫ m =
        boundaryUnion.leg j ≫ (germSumCone (D i).compact boundaryUnion.apex.compact).rightMap := by
  classical
  let p := germSumCone (D i).compact boundaryUnion.apex.compact
  let f (j : ι) : germOf (D j).germRep ⟶ germOf (sum (D i).germRep boundaryUnion.apex.germRep) :=
    if h : j = i then eqToHom (congrArg (fun k => germOf (D k).germRep) h) ≫ p.leftMap
    else boundaryUnion.leg j ≫ p.rightMap
  refine ⟨boundaryUnion.desc f, ?_, ?_⟩
  · rw [boundaryUnion.leg_desc, show f i = p.leftMap by simp [f]; exact Category.id_comp _]
  · intro j hj
    rw [boundaryUnion.leg_desc]
    exact dite_eq_right hj

theorem leg_injective (i : ι) : Function.Injective (point (boundaryUnion.leg i)) := by
  obtain ⟨m, hm, _⟩ := boundaryUnion.separate_leg i
  intro x y e
  apply germSumCone_left_injective (D i).compact boundaryUnion.apex.compact
  rw [← hm, point_comp, point_comp, e]

theorem leg_range_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (range (point (boundaryUnion.leg i))) (range (point (boundaryUnion.leg j))) := by
  obtain ⟨m, hm, hn⟩ := boundaryUnion.separate_leg i
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  apply disjoint_left.mp (germSumCone_disjoint (D i).compact boundaryUnion.apex.compact) ⟨x, rfl⟩
  refine ⟨point (boundaryUnion.leg j) y, ?_⟩
  erw [← point_comp (Z := sum (D i).germRep boundaryUnion.apex.germRep), ← hn j hij.symm,
    ← hm, point_comp, point_comp, e]

theorem leg_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (spatialImage (boundaryUnion.leg i)) (spatialImage (boundaryUnion.leg j)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  exact disjoint_left.mp (boundaryUnion.leg_range_disjoint hij) ⟨x, rfl⟩ ⟨y, Subtype.ext e⟩

end Wormholes.Source.SmoothStack.GermRep.BoundaryUnion
