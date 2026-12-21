module

public import Wormholes.GermCooriented
public import Wormholes.GermReflectionSmooth
public import Wormholes.GermSpatialSlice

/-!
# Pointwise fixing, coorientation reversing reflections on smooth germs
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter CategoryTheory
open scoped Topology

universe u v w r i

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
    (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)

/-- The reflection before lifting to a structure group. The dual
hypersurface has the opposite arrow of time. -/
structure TimeReflection {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
    (A : CoorientedSlice.{u} smoothModel) where
  change : A ⟶ (CoorientedSlice.dual smoothModel).obj A
  fixed : change.val.FixesSlice
  twice : change ≫ (CoorientedSlice.dual smoothModel).map change = 𝟙 A

namespace TimeReflection
variable {smoothModel} {A B : CoorientedSlice.{u} smoothModel}

def iso (r : TimeReflection A) : A ≅ (CoorientedSlice.dual smoothModel).obj A where
  hom := r.change
  inv := (CoorientedSlice.dual smoothModel).map r.change
  hom_inv_id := r.twice
  inv_hom_id := by
    have h := congrArg ((CoorientedSlice.dual smoothModel).map) r.twice
    exact h

def dual (r : TimeReflection A) : TimeReflection ((CoorientedSlice.dual smoothModel).obj A) where
  change := (CoorientedSlice.dual smoothModel).map r.change
  fixed := r.fixed
  twice := r.iso.inv_hom_id

@[simp] theorem dual_dual (r : TimeReflection A) : r.dual.dual = r := rfl

end TimeReflection

namespace Cylinder
variable (X : Type u) [TopologicalSpace X] [ChartedSpace ModelSpace X]
    [IsManifold smoothModel ∞ X] [CompactSpace X]

/-- The cooriented hypersurface at time zero in a product neighborhood. -/
def slice : CoorientedSlice.{u} ((𝓘(ℝ, ℝ)).prod smoothModel) where
  space := ℝ × X
  slice := zero X
  compact := isCompact_zero X
  sides := sides X

def timeReflection : TimeReflection (slice smoothModel X) where
  change := ⟨Arrow.mk (reflection X), Arrow.mk_smooth.mpr (reflection_smooth smoothModel X),
    Arrow.mk_carries.mpr (reflection_carries X)⟩
  fixed := (Arrow.fixesSlice_mk_iff (reflection X)).mpr fun p h => reflection_fixed X p h
  twice := Subtype.ext (reflection_square X)

theorem reflected_point (x : X) :
    (timeReflection smoothModel X).change.val.onSlice (zeroHomeomorph X x) = zeroHomeomorph X x :=
  (Arrow.fixesSlice_iff _).mp (timeReflection smoothModel X).fixed _

end Cylinder

end Wormholes.Spatial.Germ
