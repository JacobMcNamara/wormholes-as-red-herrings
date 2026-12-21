module

public import Wormholes.GermDoubleChart
public import Wormholes.GermJointAtlas

/-!
# A smooth structure on the quotient neighborhood

The original transition maps on both sides of the gluing induce
the smooth structure. Smoothness here includes the inverse charts.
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
open scoped Manifold ContDiff
variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} [ChartedSpace ModelSpace X]
    [ChartedSpace ModelSpace Y]


theorem smooth_transition (hf : ContMDiffOn smoothModel smoothModel ∞ e e.source) :
    ContMDiffOn smoothModel smoothModel ∞ ((rightLift e hW).symm ∘ leftLift e hW)
      ((leftLift e hW).source ∩ leftLift e hW ⁻¹' (rightLift e hW).target) := by
  exact (hf.mono (fun _ h => (transition e hW h).1)).congr
    (fun _ h => (transition e hW h).2)

theorem smooth_transition_symm (hg : ContMDiffOn smoothModel smoothModel ∞ e.symm e.target) :
    ContMDiffOn smoothModel smoothModel ∞ ((leftLift e hW).symm ∘ rightLift e hW)
      ((rightLift e hW).source ∩ rightLift e hW ⁻¹' (leftLift e hW).target) := by
  exact (hg.mono (fun _ h => (transition_symm e hW h).1)).congr
    (fun _ h => (transition_symm e hW h).2)

theorem atlas [IsManifold smoothModel ∞ X] [IsManifold smoothModel ∞ Y]
    (hf : ContMDiffOn smoothModel smoothModel ∞ e e.source) (hg : ContMDiffOn smoothModel smoothModel ∞
      e.symm e.target) :
    ∃ c : ChartedSpace ModelSpace W, letI := c
      IsManifold smoothModel ∞ W ∧
      ContMDiffOn smoothModel smoothModel ∞ (leftLift e hW) (leftLift e hW).source ∧
      ContMDiffOn smoothModel smoothModel ∞ (leftLift e hW).symm (leftLift e hW).target ∧
      ContMDiffOn smoothModel smoothModel ∞ (rightLift e hW) (rightLift e hW).source ∧
      ContMDiffOn smoothModel smoothModel ∞ (rightLift e hW).symm (rightLift e hW).target :=
  JointAtlas.exists_manifold smoothModel _ _ (charts_cover e hW)
    (smooth_transition e hW hf) (smooth_transition_symm e hW hg)

end Wormholes.Spatial.Germ.Double
