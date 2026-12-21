module

public import Wormholes.GermSides
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Compactness.Compact

/-! # The cylinder slice and its time reflection -/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter Set
open scoped Topology

universe u

/-- The spatial slice at time zero. -/
def zero (X : Type u) : Set (ℝ × X) := {p | p.1 = 0}

/-- The positive-time side of the cylinder. -/
def future (X : Type u) : Set (ℝ × X) := {p | 0 < p.1}

/-- The negative-time side of the cylinder. -/
def past (X : Type u) : Set (ℝ × X) := {p | p.1 < 0}

variable (X : Type u) [TopologicalSpace X]

/-- Global time reflection, leaving the spatial coordinate unchanged. -/
def reflectionHomeomorph : (ℝ × X) ≃ₜ (ℝ × X) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

@[simp] theorem reflectionHomeomorph_apply (p : ℝ × X) :
    reflectionHomeomorph X p = (-p.1, p.2) := rfl

@[simp] theorem reflectionHomeomorph_symm_apply (p : ℝ × X) :
    (reflectionHomeomorph X).symm p = (-p.1, p.2) := rfl

/-- Reflection as a representative of a germ along the zero slice. -/
def reflection : Map (zero X) (zero X) where
  partialHomeomorph := (reflectionHomeomorph X).toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps := by
    intro p hp
    change p.1 = 0 at hp
    change -p.1 = 0
    exact neg_eq_zero.mpr hp
  back := by
    intro p hp
    change p.1 = 0 at hp
    change -p.1 = 0
    exact neg_eq_zero.mpr hp

@[simp] theorem reflection_apply (p : ℝ × X) :
    (reflection X).partialHomeomorph p = (-p.1, p.2) := rfl

@[simp] theorem reflection_symm_apply (p : ℝ × X) :
    (reflection X).partialHomeomorph.symm p = (-p.1, p.2) := rfl

/-- Reflection fixes the distinguished slice pointwise. -/
theorem reflection_fixed (p : ℝ × X) (hp : p ∈ zero X) :
    (reflection X).partialHomeomorph p = p := by
  obtain ⟨t,x⟩ := p
  change t = 0 at hp
  simp [hp]

/-- Applying the reflection germ twice gives the identity germ. -/
theorem reflection_square :
    (Arrow.mk (reflection X)).trans (Arrow.mk (reflection X)) = Arrow.refl (zero X) := by
  apply Arrow.mk_eq.mpr
  intro p hp
  exact Eventually.of_forall fun q => by
    change (-(-q.1), q.2) = q
    simp

/-- The zero slice is canonically homeomorphic to the original space. -/
def zeroHomeomorph : X ≃ₜ zero X where
  toFun x := ⟨(0,x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

@[simp] theorem zeroHomeomorph_apply (x : X) :
    (zeroHomeomorph X x).val = (0,x) := rfl

omit [TopologicalSpace X] in
theorem zero_eq_range : zero X = Set.range (fun x : X => ((0 : ℝ),x)) := by
  ext p
  constructor
  · intro hp
    exact ⟨p.2, Prod.ext hp.symm rfl⟩
  · rintro ⟨x,rfl⟩
    rfl

theorem isCompact_zero [CompactSpace X] : IsCompact (zero X) := by
  rw [zero_eq_range]
  exact isCompact_range (continuous_const.prodMk continuous_id)

instance compactSpace_zero [CompactSpace X] : CompactSpace (zero X) :=
  isCompact_iff_compactSpace.mp (isCompact_zero X)

theorem isClosed_zero : IsClosed (zero X) := isClosed_eq continuous_fst continuous_const

theorem isOpen_future : IsOpen (future X) := isOpen_lt continuous_const continuous_fst

theorem isOpen_past : IsOpen (past X) := isOpen_lt continuous_fst continuous_const

omit [TopologicalSpace X] in
theorem future_eq_prod : future X = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  ext p
  simp [future]

omit [TopologicalSpace X] in
theorem past_eq_prod : past X = Set.Iio (0 : ℝ) ×ˢ Set.univ := by
  ext p
  simp [past]

theorem zero_subset_closure_future : zero X ⊆ closure (future X) := by
  rw [future_eq_prod, closure_prod_eq, closure_Ioi, closure_univ]
  intro p hp
  exact ⟨le_of_eq hp.symm, Set.mem_univ _⟩

theorem zero_subset_closure_past : zero X ⊆ closure (past X) := by
  rw [past_eq_prod, closure_prod_eq, closure_Iio, closure_univ]
  intro p hp
  exact ⟨le_of_eq hp, Set.mem_univ _⟩

/-- The two time directions coorient the cylinder slice. -/
def sides : Sides (zero X) where
  future := future X
  past := past X
  open_future := isOpen_future X
  open_past := isOpen_past X
  accum_future := zero_subset_closure_future X
  accum_past := zero_subset_closure_past X
  local_sides _ _ := Eventually.of_forall fun p => by
    change (p.1 = 0 ↔ ¬0 < p.1 ∧ ¬p.1 < 0) ∧ ¬(0 < p.1 ∧ p.1 < 0)
    exact ⟨⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h.1) (not_lt.mp h.2)⟩,
      fun h => lt_asymm h.1 h.2⟩

/-- Time reflection exchanges the chosen future and past. -/
theorem reflection_carries : (reflection X).Carries (sides X) (sides X).reverse := by
  intro p hp
  apply Eventually.of_forall
  intro q
  change (0 < q.1 ↔ -q.1 < 0) ∧ (q.1 < 0 ↔ 0 < -q.1)
  simp

end Wormholes.Spatial.Germ.Cylinder
