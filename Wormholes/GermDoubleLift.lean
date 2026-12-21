module

public import Wormholes.GermDoubleHausdorff
public import Wormholes.GermOpenLift

/-!
# Gluing charts on an open part of the quotient

On the overlap of the two charts, the coordinate change is precisely
the original partial homeomorphism, also in the reverse direction.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Double

open Filter
open scoped Topology

open Set Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y) {U : Set X} {V : Set Y}
  {W : Set (Double e)} [Nonempty X] [Nonempty Y] [Nonempty W] (hW : IsOpen W)


def leftLift : OpenPartialHomeomorph X W := openLift (left_open e) hW
def rightLift : OpenPartialHomeomorph Y W := openLift (right_open e) hW

omit [Nonempty Y] in
theorem leftLift_source : (leftLift e hW).source = left e ⁻¹' W := openLift_source _ _
omit [Nonempty X] in
theorem rightLift_source : (rightLift e hW).source = right e ⁻¹' W := openLift_source _ _

omit [Nonempty Y] in
theorem leftLift_val {x : X} (h : x ∈ (leftLift e hW).source) : (leftLift e hW x).val = left e x :=
  openLift_apply (left_open e) hW (by rwa [leftLift_source] at h)

omit [Nonempty X] in
theorem rightLift_val {y : Y} (h : y ∈ (rightLift e hW).source) : (rightLift e hW y).val = right e y :=
  openLift_apply (right_open e) hW (by rwa [rightLift_source] at h)

theorem charts_cover (z : W) : z ∈ (leftLift e hW).target ∨ z ∈ (rightLift e hW).target := by
  unfold leftLift rightLift
  rw [openLift_target,openLift_target]
  exact cover e z

theorem charts_eq {x : X} {y : Y} (hx : x ∈ (leftLift e hW).source)
    (hy : y ∈ (rightLift e hW).source) : leftLift e hW x = rightLift e hW y ↔ x ∈ e.source ∧ e x = y := by
  rw [← left_eq_right e, ← leftLift_val e hW hx, ← rightLift_val e hW hy]
  exact Subtype.ext_iff

theorem transition {x : X} (hx : x ∈ (leftLift e hW).source ∩ leftLift e hW ⁻¹' (rightLift e hW).target) :
    x ∈ e.source ∧ ((rightLift e hW).symm ∘ leftLift e hW) x = e x := by
  have ht : leftLift e hW x ∈ (rightLift e hW).target := hx.2
  have ha := (charts_eq e hW hx.1 ((rightLift e hW).map_target ht)).mp ((rightLift e hW).right_inv ht).symm
  exact ⟨ha.1,ha.2.symm⟩

theorem transition_symm {y : Y} (hy : y ∈ (rightLift e hW).source ∩ rightLift e hW ⁻¹' (leftLift e hW).target) :
    y ∈ e.target ∧ ((leftLift e hW).symm ∘ rightLift e hW) y = e.symm y := by
  have ht : rightLift e hW y ∈ (leftLift e hW).target := hy.2
  have ha := (charts_eq e hW ((leftLift e hW).map_target ht) hy.1).mp ((leftLift e hW).right_inv ht)
  exact ⟨ha.2 ▸ e.map_source ha.1,
    (e.left_inv ha.1).symm.trans (congrArg e.symm ha.2)⟩

end Wormholes.Spatial.Germ.Double
