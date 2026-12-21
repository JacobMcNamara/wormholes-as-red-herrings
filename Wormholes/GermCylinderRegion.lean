module

public import Wormholes.GermCylinder
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.NhdsSet

/-!
# A finite cylinder and its two boundary germs

For s > 0 the cylinder [0,s] × X has boundary slices at 0 and s.
The arrow of time points into the region at 0 and out of it at s.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter Set
open scoped Topology

universe u

def region (s : ℝ) (X : Type u) : Set (ℝ × X) := {z | z.1 ∈ Icc 0 s}

variable (s : ℝ) (X : Type u)

theorem region_eq_prod : region s X = Icc (0 : ℝ) s ×ˢ univ := by
  ext z
  simp [region]

variable [TopologicalSpace X]

def regionHomeomorph : (Icc (0 : ℝ) s × X) ≃ₜ region s X where
  toFun z := ⟨(z.1.val,z.2),z.1.property⟩
  invFun z := (⟨z.val.1,z.property⟩,z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

theorem regionHomeomorph_apply (t : Icc (0 : ℝ) s) (x : X) :
    (regionHomeomorph s X (t,x)).val = (t.val,x) := rfl

theorem isCompact_region [CompactSpace X] : IsCompact (region s X) := by
  rw [region_eq_prod]
  exact isCompact_Icc.prod isCompact_univ

instance compactSpace_region [CompactSpace X] : CompactSpace (region s X) :=
  isCompact_iff_compactSpace.mp (isCompact_region s X)

theorem isClosed_region : IsClosed (region s X) := isClosed_Icc.preimage continuous_fst

theorem interior_region : interior (region s X) = {z : ℝ × X | 0 < z.1 ∧ z.1 < s} := by
  rw [region_eq_prod, interior_prod_eq, interior_Icc, interior_univ]
  ext z
  simp

theorem frontier_region (hs : 0 < s) :
    frontier (region s X) = {z : ℝ × X | z.1 = 0 ∨ z.1 = s} := by
  rw [region_eq_prod, frontier_prod_univ_eq, frontier_Icc hs.le]
  ext z
  simp

theorem region_incoming (hs : 0 < s) (p : ℝ × X) (hp : p.1 = 0) :
    region s X =ᶠ[𝓝 p] {z : ℝ × X | 0 ≤ z.1} := by
  have ht : p.1 < s := hp.trans_lt hs
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with z hz
  exact and_iff_left (le_of_lt (show z.1 < s from hz))

theorem region_outgoing (hs : 0 < s) (p : ℝ × X) (hp : p.1 = s) :
    region s X =ᶠ[𝓝 p] {z : ℝ × X | z.1 ≤ s} := by
  have ht : 0 < p.1 := hs.trans_eq hp.symm
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  exact and_iff_right (le_of_lt (show 0 < z.1 from hz))

theorem region_incoming_germ (hs : 0 < s) :
    region s X =ᶠ[𝓝ˢ (zero X)] {z : ℝ × X | 0 ≤ z.1} :=
  eventually_nhdsSet_iff_forall.mpr fun p hp => region_incoming s X hs p hp

theorem region_outgoing_germ (hs : 0 < s) :
    region s X =ᶠ[𝓝ˢ {z : ℝ × X | z.1 = s}] {z : ℝ × X | z.1 ≤ s} :=
  eventually_nhdsSet_iff_forall.mpr fun p hp => region_outgoing s X hs p hp

theorem region_incoming_sides (hs : 0 < s) :
    ∀ᶠ z in 𝓝ˢ (zero X), (z ∈ interior (region s X) ↔ z ∈ (sides X).future) ∧
      (z ∉ region s X ↔ z ∈ (sides X).past) := by
  rw [interior_region]
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  have ht : p.1 < s := (show p.1 = 0 from hp).trans_lt hs
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with z hz
  change (0 < z.1 ∧ z.1 < s ↔ 0 < z.1) ∧ (¬(0 ≤ z.1 ∧ z.1 ≤ s) ↔ z.1 < 0)
  have h : z.1 < s := hz
  simp [h,h.le]

theorem region_outgoing_sides (hs : 0 < s) :
    ∀ᶠ z in 𝓝ˢ (zero X), ((s + z.1,z.2) ∈ interior (region s X) ↔ z ∈ (sides X).past) ∧
      ((s + z.1,z.2) ∉ region s X ↔ z ∈ (sides X).future) := by
  rw [interior_region]
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  have ht : 0 < s + p.1 := by rw [show p.1 = 0 from hp, add_zero]; exact hs
  have hc : Continuous (fun z : ℝ × X => s + z.1) := continuous_const.add continuous_fst
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
  change (0 < s + z.1 ∧ s + z.1 < s ↔ z.1 < 0) ∧
    (¬(0 ≤ s + z.1 ∧ s + z.1 ≤ s) ↔ 0 < z.1)
  have h : 0 < s + z.1 := hz
  simp [h,h.le]

end Wormholes.Spatial.Germ.Cylinder
