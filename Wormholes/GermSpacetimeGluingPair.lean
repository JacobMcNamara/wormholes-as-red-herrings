module

public import Wormholes.GermSpacetimeComponent

/-!
# Gluing along a disjoint union of two spatial manifolds

The images of the two inclusions cover the common boundary.
Check injectivity on each summand and disjointness between
the summands. The incoming and outgoing conditions can also
be checked separately.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory StructuredRegion

universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {A B C D : StructuredRegion action} (a : C ⟶ A) (b : D ⟶ A) {c : C ⟶ B} {d : D ⟶ B}

def pairDesc : (sumCone C D).apex ⟶ A := ((sumCone C D).universal a b).choose

theorem pairDesc_left : (sumCone C D).leftMap ≫ pairDesc a b = a :=
  ((sumCone C D).universal a b).choose_spec.1.1

theorem pairDesc_right : (sumCone C D).rightMap ≫ pairDesc a b = b :=
  ((sumCone C D).universal a b).choose_spec.1.2

theorem point_pairDesc_left (x : C.region.carrier) :
    Region.point (pairDesc a b).val (Region.point (sumCone C D).leftMap.val x) =
      Region.point a.val x := by
  rw [← Region.point_comp, ← comp_val, pairDesc_left]

theorem point_pairDesc_right (x : D.region.carrier) :
    Region.point (pairDesc a b).val (Region.point (sumCone C D).rightMap.val x) =
      Region.point b.val x := by
  rw [← Region.point_comp, ← comp_val, pairDesc_right]

theorem image_pairDesc :
    Region.image (pairDesc a b).val = Region.image a.val ∪ Region.image b.val := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rcases sumCone_cover C D x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨y, congrArg Subtype.val (point_pairDesc_left a b y).symm⟩
    · exact Or.inr ⟨y, congrArg Subtype.val (point_pairDesc_right a b y).symm⟩
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨Region.point (sumCone C D).leftMap.val x, congrArg Subtype.val (point_pairDesc_left a b x)⟩
    · exact ⟨Region.point (sumCone C D).rightMap.val y, congrArg Subtype.val (point_pairDesc_right a b y)⟩

theorem pairDesc_injective (ha : Function.Injective (Region.point a.val))
    (hb : Function.Injective (Region.point b.val)) (hd : Disjoint (Region.image a.val) (Region.image b.val)) :
    Function.Injective (Region.point (pairDesc a b).val) := by
  intro x y he
  rcases sumCone_cover C D x with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases sumCone_cover C D y with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    simp only [point_pairDesc_left, point_pairDesc_right] at he
  · rw [ha he]
  · exact (disjoint_left.mp hd ⟨s, rfl⟩ ⟨t, congrArg Subtype.val he.symm⟩).elim
  · exact (disjoint_left.mp hd ⟨t, rfl⟩ ⟨s, congrArg Subtype.val he⟩).elim
  · rw [hb he]

theorem pairDesc_facing (h : Region.Facing a.val c.val) (k : Region.Facing b.val d.val) :
    Region.Facing (pairDesc a b).val (pairDesc c d).val := by
  let U : Bool → Region (rule smoothModel) := fun i => if i then D.region else C.region
  let l : ∀ i, U i ⟶ (sumCone C D).apex.region
    | false => (sumCone C D).leftMap.val
    | true => (sumCone C D).rightMap.val
  refine Region.facing_of_cover (Rule.etale_open smoothModel (spaces smoothModel)) l ?_ ?_
  · intro x
    rcases sumCone_cover C D x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
  · rintro (_ | _)
    · change Region.Facing ((sumCone C D).leftMap.val ≫ _) ((sumCone C D).leftMap.val ≫ _)
      rw [← comp_val, ← comp_val, pairDesc_left, pairDesc_left]
      exact h
    · change Region.Facing ((sumCone C D).rightMap.val ≫ _) ((sumCone C D).rightMap.val ≫ _)
      rw [← comp_val, ← comp_val, pairDesc_right, pairDesc_right]
      exact k

end Wormholes.Spatial.Germ.Spacetime
