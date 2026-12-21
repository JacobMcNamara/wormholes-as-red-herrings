module

public import Wormholes.PinCTimeEquiv
public import Wormholes.GermCylinderLift

/-!
# A tube germ in the original time coordinate

The product chart lands in the open strip of the real cylinder. Its germ
therefore identifies the neighborhoods of the identified slices without a reparametrization
of time. Component identities of a bundle homeomorphism in the product
chart give the corresponding identities of germs.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Wormholes.Spatial.Germ Wormholes.Spatial.Germ.Cylinder
open Set Filter

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "TotalSpace" => FiberBundleCore.TotalSpace (c.core base hb)
local notation "S" => FiberBundleCore.TotalSpace (c.sliceCore base hb)
local notation "productCoordinates" => c.toProduct base hb

/-- The subspace over time zero in the original total space. -/
def zeroSlice : Set (TotalSpace) := {p | p.proj.1.val = 0}

/-- The chart retains the original time and is invertible on the open strip. -/
def stripChart : OpenPartialHomeomorph (TotalSpace) (ℝ × S) where
  toFun p := ((productCoordinates p).1.val, (productCoordinates p).2)
  invFun q := (productCoordinates).symm (realTime c.width q.1, q.2)
  source := univ
  target := Ioo (-b) b ×ˢ univ
  map_source' p _ := ⟨(productCoordinates p).1.property, mem_univ _⟩
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    rw [realTime_val, Prod.mk.eta, Homeomorph.symm_apply_apply]
  right_inv' q hq := by
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext (congrArg Subtype.val (realTime_val c.width ⟨q.1, hq.1⟩)) rfl
  open_source := isOpen_univ
  open_target := isOpen_Ioo.prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_subtype_val.comp (productCoordinates).continuous.fst).prodMk
      (productCoordinates).continuous.snd).continuousOn
  continuousOn_invFun := by
    intro q hq
    have h : ContinuousAt (realTime c.width) q.1 :=
      tendsto_subtype_rng.mpr (realTime_deriv c.width hq.1).continuousAt
    exact ((productCoordinates).symm.continuous.continuousAt.comp
      ((h.comp continuousAt_fst).prodMk_nhds continuousAt_snd)).continuousWithinAt

def germMap : Map (c.zeroSlice base hb) (zero S) where
  partialHomeomorph := c.stripChart base hb
  source := subset_univ _
  target := by
    intro q hq
    change q.1 = 0 at hq
    exact ⟨hq.symm ▸ (zeroTime c.width).property, mem_univ _⟩
  maps _ hp := hp
  back := by
    intro q hq
    change q.1 = 0 at hq
    change (realTime c.width q.1).val = 0
    rw [hq]
    exact congrArg Subtype.val (realTime_val c.width (zeroTime c.width))

theorem germMap_source : (c.germMap base hb).partialHomeomorph.source = univ := rfl

theorem germMap_target : (c.germMap base hb).partialHomeomorph.target = Ioo (-b) b ×ˢ univ := rfl

theorem germMap_apply (p : TotalSpace) :
    (c.germMap base hb).partialHomeomorph p = (p.proj.1.val, (productCoordinates p).2) := rfl

theorem germMap_symm_apply (s : Times b) (x : S) :
    (c.germMap base hb).partialHomeomorph.symm (s.val, x) = (productCoordinates).symm (s, x) := by
  change (productCoordinates).symm (realTime c.width s.val, x) = _
  rw [realTime_val]

def germ : Arrow (c.zeroSlice base hb) (zero S) := Arrow.mk (c.germMap base hb)

variable (F : (c.core base hb).TotalSpace ≃ₜ (c.core base hb).TotalSpace)
  (hF : ∀ p : (c.core base hb).TotalSpace, F p ∈ c.zeroSlice base hb ↔ p ∈ c.zeroSlice base hb)

def zeroSliceMap : Map (c.zeroSlice base hb) (c.zeroSlice base hb) where
  partialHomeomorph := F.toOpenPartialHomeomorph
  source := subset_univ _
  target := subset_univ _
  maps p hp := (hF p).mpr hp
  back p hp := (hF (F.symm p)).mp (by rw [Homeomorph.apply_symm_apply]; exact hp)

def zeroSliceArrow : Arrow (c.zeroSlice base hb) (c.zeroSlice base hb) := Arrow.mk (c.zeroSliceMap base hb F hF)

theorem zeroSlice_iff_neg (ht : ∀ p : TotalSpace, (F p).proj.1.val = -p.proj.1.val) (p : TotalSpace) :
    F p ∈ c.zeroSlice base hb ↔ p ∈ c.zeroSlice base hb := by
  change (F p).proj.1.val = 0 ↔ p.proj.1.val = 0
  rw [ht, neg_eq_zero]

theorem zeroSlice_iff_time (ht : ∀ p : TotalSpace, (F p).proj.1.val = p.proj.1.val) (p : TotalSpace) :
    F p ∈ c.zeroSlice base hb ↔ p ∈ c.zeroSlice base hb := by
  change (F p).proj.1.val = 0 ↔ p.proj.1.val = 0
  rw [ht]

variable (f : (c.sliceCore base hb).TotalSpace ≃ₜ (c.sliceCore base hb).TotalSpace)

theorem germ_reflected (ht : ∀ p : TotalSpace, (F p).proj.1.val = -p.proj.1.val)
    (hs : ∀ p : TotalSpace, (productCoordinates (F p)).2 = f (productCoordinates p).2) :
    (c.zeroSliceArrow base hb F hF).trans (c.germ base hb) =
      (c.germ base hb).trans (reflected f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext (ht p) (hs p)

theorem germ_vertical (ht : ∀ p : TotalSpace, (F p).proj.1.val = p.proj.1.val)
    (hs : ∀ p : TotalSpace, (productCoordinates (F p)).2 = f (productCoordinates p).2) :
    (c.zeroSliceArrow base hb F hF).trans (c.germ base hb) =
      (c.germ base hb).trans (vertical f) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext (ht p) (hs p)

end Wormholes.PinPlus.PinC.Tube
