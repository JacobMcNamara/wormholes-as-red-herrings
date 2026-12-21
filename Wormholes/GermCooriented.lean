module

public import Wormholes.GermConditions

/-!
# Smooth germs of spacetime with an arrow of time

This intermediate construction allows any compact subset with two
specified sides. The spatial manifolds of §3.1 also require the local
hypersurface condition and the 𝓧-structure. A morphism here preserves
the two sides and is smooth in both directions on a neighborhood.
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

/-- A cooriented compact subset of a smooth spacetime. This construction
works even before imposing the local hypersurface condition and specifying
the 𝓧-structures. Both conditions can then be imposed on the objects. -/
structure CoorientedSlice extends Slice.{u} where
  [charted : ChartedSpace ModelSpace space]
  [smooth : IsManifold smoothModel ∞ space]
  compact : IsCompact slice
  sides : Sides slice

attribute [instance] CoorientedSlice.charted CoorientedSlice.smooth

namespace CoorientedSlice
variable {smoothModel}

/-- A germ of diffeomorphism along the slice preserving the arrow
of time. The construction at this stage has no other source data. -/
def CoorientationPreservingIso (A B : CoorientedSlice.{u} smoothModel) :=
  {f : Arrow A.slice B.slice // Arrow.Smooth smoothModel smoothModel f ∧ f.Carries A.sides B.sides}

instance : Groupoid.{u} (CoorientedSlice.{u} smoothModel) where
  Hom := CoorientationPreservingIso
  id A := ⟨.refl _, Arrow.smooth_refl smoothModel A.slice, Arrow.carries_refl A.sides⟩
  comp f g := ⟨f.val.trans g.val, f.property.1.trans g.property.1,
    f.property.2.trans g.property.2⟩
  id_comp f := Subtype.ext (Arrow.refl_trans f.val)
  comp_id f := Subtype.ext (Arrow.trans_refl f.val)
  assoc f g k := Subtype.ext (Arrow.assoc f.val g.val k.val)
  inv f := ⟨f.val.symm, f.property.1.symm, f.property.2.symm⟩
  inv_comp f := Subtype.ext (Arrow.symm_trans_self f.val)
  comp_inv f := Subtype.ext (Arrow.self_trans_symm f.val)

variable (smoothModel)

/-- Forget the coorientation while retaining the entire ambient map germ. -/
def ambient : CoorientedSlice.{u} smoothModel ⥤ Slice.{u} where
  obj A := A.toSlice
  map f := f.val

instance : (ambient smoothModel).Faithful where
  map_injective := fun h => Subtype.ext h

/-- Reverse the arrow of time, keeping the same germ of spacetime.
On isomorphisms the covariant functor acts by (f^∨)⁻¹. -/
def dual : CoorientedSlice.{u} smoothModel ⥤ CoorientedSlice.{u} smoothModel where
  obj A := { A with sides := A.sides.reverse }
  map f := ⟨f.val, f.property.1, f.property.2.reverse⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem dual_twice (A : CoorientedSlice.{u} smoothModel) : (dual smoothModel).obj ((dual smoothModel).obj A) = A := rfl

theorem dual_involutive : dual.{u} smoothModel ⋙ dual smoothModel = 𝟭 _ := by rfl

theorem ambient_dual : dual.{u} smoothModel ⋙ ambient smoothModel = ambient smoothModel := by rfl

end CoorientedSlice

end Wormholes.Spatial.Germ
