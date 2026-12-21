module

public import Wormholes.PinPlusClifford

/-!
# Orthogonal changes of coordinates for the stabilized lift

Each change of coordinates acts on the original space and on all three
copies of the same auxiliary space. The induced Clifford isomorphisms
compose and carry the lifted π rotations to the corresponding π rotations
in the new coordinates.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V W U L M N : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  (f : V ≃ₗᵢ[ℝ] W) (g : L ≃ₗᵢ[ℝ] M)

private theorem prod_left (x : V) :
    (f.withLpProdCongr 2 g) (left x) = left (f x) := by
  change WithLp.toLp 2 (f x, g 0) = WithLp.toLp 2 (f x, 0)
  rw [map_zero]

private theorem prod_right (y : L) :
    (f.withLpProdCongr 2 g) (right y) = right (g y) := by
  change WithLp.toLp 2 (f 0, g y) = WithLp.toLp 2 (0, g y)
  rw [map_zero]

/-- The isometry on the sum of the original space and three copies of the line. -/
def stabilizedIsometry : Stabilized V L ≃ₗᵢ[ℝ] Stabilized W M :=
  f.withLpProdCongr 2 (g.withLpProdCongr 2 (g.withLpProdCongr 2 g))

/-- Regard the orthogonal change of coordinates as a quadratic isometry. -/
def stabilizedFormIsometry :
    (form (Stabilized V L)).IsometryEquiv (form (Stabilized W M)) where
  toLinearEquiv := (stabilizedIsometry f g).toLinearEquiv
  map_app' x := (stabilizedIsometry f g).inner_map_map x x

/-- The induced real algebra equivalence of the stabilized Clifford algebras. -/
def stabilizedClifford :
    CliffordAlgebra (form (Stabilized V L)) ≃ₐ[ℝ] CliffordAlgebra (form (Stabilized W M)) :=
  equivOfIsometry (stabilizedFormIsometry f g)

theorem stabilizedClifford_ι (x : Stabilized V L) :
    stabilizedClifford f g (ι _ x) = ι _ (stabilizedIsometry f g x) :=
  map_apply_ι (stabilizedFormIsometry f g).toIsometry x

theorem rho_natural (n : V) (d : L) :
    stabilizedClifford f g (rho n d) = rho (f n) (g d) := by
  simp only [rho, cliffordProduct, map_mul, stabilizedClifford_ι, stabilizedIsometry, prod_left, prod_right]

theorem stabilizedClifford_trans (f' : W ≃ₗᵢ[ℝ] U) (g' : M ≃ₗᵢ[ℝ] N) :
    (stabilizedClifford f g).trans (stabilizedClifford f' g') =
      stabilizedClifford (f.trans f') (g.trans g') := by
  unfold stabilizedClifford
  rw [equivOfIsometry_trans]
  rfl

theorem stabilizedClifford_refl :
    stabilizedClifford (LinearIsometryEquiv.refl ℝ V) (LinearIsometryEquiv.refl ℝ L) =
      AlgEquiv.refl := by
  exact equivOfIsometry_refl

end Wormholes.PinPlus
