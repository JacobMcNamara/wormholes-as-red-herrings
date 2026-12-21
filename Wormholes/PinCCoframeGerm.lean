module

public import Wormholes.PinCCoframeEquiv
public import Wormholes.PinCTimeGerm
public import Wormholes.GermLiftComposite

/-!
# Germs at time zero under a change of coframes

The normalized chart preserves the time coordinate throughout
the strip. For a homeomorphism preserving the slice at t = 0,
passing to its germ and expressing it in the normalized gauge
commute.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Wormholes.Spatial.Germ Wormholes.Spatial.Germ.Cylinder
open Set Filter

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (coframes : TimeDependentCoframes V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "TotalSpace" => FiberBundleCore.TotalSpace (coframes.core base hb)
local notation "B" => FiberBundleCore.TotalSpace (coframes.fixed.core base hb)
local notation "S" => FiberBundleCore.TotalSpace (coframes.fixed.sliceCore base hb)
local notation "normalization" => coframes.normalize base hb

def zeroSlice : Set (TotalSpace) := {p | p.proj.1.val = 0}

/-- The normalized gauge, restricted as an ambient map along the slice. -/
def normalizeMap : Map (coframes.zeroSlice base hb) (coframes.fixed.zeroSlice base hb) where
  partialHomeomorph := (normalization).toOpenPartialHomeomorph
  source := subset_univ _
  target := subset_univ _
  maps _ hp := hp
  back _ hp := hp

/-- The coframe chart in the original time coordinate. -/
def germ : Arrow (coframes.zeroSlice base hb) (zero S) :=
  (Arrow.mk (coframes.normalizeMap base hb)).trans (coframes.fixed.germ base hb)

variable (F : (coframes.core base hb).TotalSpace ≃ₜ (coframes.core base hb).TotalSpace)
  (hF : ∀ p : (coframes.core base hb).TotalSpace, F p ∈ coframes.zeroSlice base hb ↔
    p ∈ coframes.zeroSlice base hb)

def zeroSliceMap : Map (coframes.zeroSlice base hb) (coframes.zeroSlice base hb) where
  partialHomeomorph := F.toOpenPartialHomeomorph
  source := subset_univ _
  target := subset_univ _
  maps p hp := (hF p).mpr hp
  back p hp := (hF (F.symm p)).mp (by rw [Homeomorph.apply_symm_apply]; exact hp)

def zeroSliceArrow : Arrow (coframes.zeroSlice base hb) (coframes.zeroSlice base hb) :=
    Arrow.mk (coframes.zeroSliceMap base hb F hF)

include hF in
theorem normalize_zeroSlice_iff (p : B) :
    (((normalization).symm.trans F).trans (normalization)) p ∈ coframes.fixed.zeroSlice base hb ↔
      p ∈ coframes.fixed.zeroSlice base hb :=
  hF ((normalization).symm p)

private theorem transport_comparison {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {D : Set X} {A : Set Y} {W : Set Z}
    (e : Map D A) (f : Map D D) (g : Map A W) (k : Map A A)
    (h : ∀ p, k.partialHomeomorph p = e.partialHomeomorph (f.partialHomeomorph (e.partialHomeomorph.symm p))) :
    Arrow.transport ((Arrow.mk e).trans (Arrow.mk g)) (Arrow.mk f) =
      Arrow.transport (Arrow.mk g) (Arrow.mk k) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => congrArg g.partialHomeomorph (h (g.partialHomeomorph.symm p)).symm

/-- Transport to cylinder coordinates agrees with the transport in the fixed frame. -/
theorem transport_zeroSliceArrow :
    Arrow.transport (coframes.germ base hb) (coframes.zeroSliceArrow base hb F hF) =
      Arrow.transport (coframes.fixed.germ base hb)
        (coframes.fixed.zeroSliceArrow base hb (((normalization).symm.trans F).trans (normalization))
          (coframes.normalize_zeroSlice_iff base hb F hF)) := by
  let e := coframes.normalizeMap base hb
  let f := coframes.zeroSliceMap base hb F hF
  let g := coframes.fixed.germMap base hb
  let k := coframes.fixed.zeroSliceMap base hb (((normalization).symm.trans F).trans (normalization))
    (coframes.normalize_zeroSlice_iff base hb F hF)
  exact transport_comparison e f g k (fun _ => rfl)

end Wormholes.PinPlus.PinC.TimeDependentCoframes
