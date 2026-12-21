module

public import Wormholes.SourceGermSum
public import Wormholes.SourceGermSumInj

/-!
# The component maps cover the disjoint union and have disjoint images
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y T : sources.GermRep}
  (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)

local notation "germSumCone" => germSumCone hx hy

theorem germSumCone_left_injective :
    Function.Injective (point (Y := sum X Y) (germSumCone).leftMap) := by
  intro x y e
  have t := congrArg Subtype.val e
  rw [germSumCone_left, point_map_val, point_map_val, sumLeft_arrow] at t
  exact Subtype.ext (Sum.inl.inj t)

theorem germSumCone_right_injective :
    Function.Injective (point (Y := sum X Y) (germSumCone).rightMap) := by
  intro x y e
  have t := congrArg Subtype.val e
  rw [germSumCone_right, point_map_val, point_map_val, sumRight_arrow] at t
  exact Subtype.ext (Sum.inr.inj t)

theorem germSumCone_disjoint :
    Disjoint (Set.range (point (Y := sum X Y) (germSumCone).leftMap))
      (Set.range (point (Y := sum X Y) (germSumCone).rightMap)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  have t := congrArg Subtype.val e
  rw [germSumCone_right, germSumCone_left, point_map_val, point_map_val,
    sumRight_arrow, sumLeft_arrow] at t
  change Sum.inr y.val = Sum.inl x.val at t
  cases t

theorem germSumCone_ranges :
    Set.range (point (Y := sum X Y) (germSumCone).leftMap) ∪ Set.range (point (Y := sum X Y) (germSumCone).rightMap) =
      Set.univ :=
  Set.eq_univ_of_forall (germSumCone_cover hx hy)

theorem germSumCone_injective (a : (germs sources).obj (sum X Y) ⟶ (germs sources).obj T)
    (hi : Function.Injective (point ((germSumCone).leftMap ≫ a)))
    (hj : Function.Injective (point ((germSumCone).rightMap ≫ a)))
    (hd : Disjoint (Set.range (point ((germSumCone).leftMap ≫ a))) (Set.range (point ((germSumCone).rightMap ≫ a)))) :
    Function.Injective (point a) := by
  have he : (germSumCone).desc ((germSumCone).leftMap ≫ a) ((germSumCone).rightMap ≫ a) = a :=
    (germSumCone).ext ((germSumCone).desc_left _ _) ((germSumCone).desc_right _ _)
  exact he ▸ sum_desc_injective hx hy _ _ hi hj hd

theorem germSumCone_injective_iff (a : (germs sources).obj (sum X Y) ⟶ (germs sources).obj T) :
    Function.Injective (point a) ↔ Function.Injective (point ((germSumCone).leftMap ≫ a)) ∧
      Function.Injective (point ((germSumCone).rightMap ≫ a)) ∧
      Disjoint (Set.range (point ((germSumCone).leftMap ≫ a))) (Set.range (point ((germSumCone).rightMap ≫ a))) := by
  constructor
  · intro ha
    refine ⟨?_,?_,?_⟩
    · intro x y e
      erw [point_comp (Y := sum X Y), point_comp (Y := sum X Y)] at e
      exact germSumCone_left_injective hx hy (ha e)
    · intro x y e
      erw [point_comp (Y := sum X Y), point_comp (Y := sum X Y)] at e
      exact germSumCone_right_injective hx hy (ha e)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,e⟩
      erw [point_comp (Y := sum X Y), point_comp (Y := sum X Y)] at e
      exact Set.disjoint_left.mp (germSumCone_disjoint hx hy) ⟨x,rfl⟩ ⟨y,ha e⟩
  · rintro ⟨hi,hj,hd⟩
    exact germSumCone_injective hx hy a hi hj hd

end Wormholes.Source.SmoothStack.GermRep
