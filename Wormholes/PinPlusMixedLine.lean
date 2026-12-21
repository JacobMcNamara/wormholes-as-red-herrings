module

public import Wormholes.PinCCoframeGauge
public import Wormholes.PinCStripWidth

/-!
# The determinant transition between two atlases with time-dependent coframes

Along a common vertical line the connection transformation law determines
the line multiplier from its value at time zero. The two spatial models,
charts and strip widths can differ. The wider strip uses the same time
coordinate throughout the overlap.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Wormholes.Spatial.Germ.Cylinder
open Set

variable {V M E ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}

/-- Normalizing both line coordinates by their temporal primitives makes
the mixed transition agree with its central value on the narrower strip. -/
theorem mixed_line (coframes : TimeDependentCoframes V E cover b) (coframes' : TimeDependentCoframes V E' U' b')
    (h : b ≤ b') (i : ChartIndex) (j : J') (x : M) (y : M') (hx : x ∈ cover i) (hy : y ∈ U' j)
    (g : Times b → pinC V)
    (hg : ∀ s ∈ Ioo (-b) b,
      HasDerivAt (fun r => (determinantCharacter V (g (realTime coframes.width r)) : ℂ))
        (↑(temporalPart (coframes.connectionForm i) (s,coframes.chart i x) - temporalPart
          (coframes'.connectionForm j) (s,coframes'.chart j y)) *
          Complex.I * (determinantCharacter V (g (realTime coframes.width s)) : ℂ)) s) (t : Times b) :
    Circle.exp (coframes'.fixed.angle j (widen h t,y)) * determinantCharacter V (g t) *
      (Circle.exp (coframes.fixed.angle i (t,x)))⁻¹ = determinantCharacter V (g (zeroTime coframes.width)) := by
  have hw : Ioo (-b) b ⊆ Ioo (-b') b' := Ioo_subset_Ioo (neg_le_neg h) h
  have eq := phase_overlap
    (a := fun s => temporalPrimitive (coframes'.connectionForm j) (s,coframes'.chart j y))
    (c := fun s => temporalPrimitive (coframes.connectionForm i) (s,coframes.chart i x))
    (a' := fun s => temporalPart (coframes'.connectionForm j) (s,coframes'.chart j y))
    (c' := fun s => temporalPart (coframes.connectionForm i) (s,coframes.chart i x))
    (g := fun s => determinantCharacter V (g (realTime coframes.width s))) coframes.width
    (fun _ hs => temporalPrimitive_time (coframes'.chart j).open_target (coframes'.smooth j) (hw hs)
      (coframes'.fixed.chart_mem j hy))
    (fun _ hs => temporalPrimitive_time (coframes.chart i).open_target (coframes.smooth i) hs
      (coframes.fixed.chart_mem i hx))
    hg (temporalPrimitive_zero _ _) (temporalPrimitive_zero _ _) t.property
  rw [realTime_val, show realTime coframes.width 0 = zeroTime coframes.width from
    realTime_val coframes.width (zeroTime coframes.width)] at eq
  exact eq

end Wormholes.PinPlus.PinC
