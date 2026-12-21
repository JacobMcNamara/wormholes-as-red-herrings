module

public import Wormholes.GermCylinder
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Gluing finite cylinders by a homeomorphism

The second cylinder starts at time s and is written in the spatial
coordinates of the first using the inverse gluing map. The images
meet precisely along their common slice. Retraction onto each closed
half allows pasting continuous maps with arbitrary topological target.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Set

/-- The space [0,s] × X. Here X is the spatial manifold. The
construction uses only the underlying topological spaces. -/
abbrev CylinderSpace (s : ℝ) (X : Type*) := ↥(Icc (0 : ℝ) s) × X

variable {s t : ℝ} {X Y Z : Type*}

def cylinderStart (hs : 0 < s) (x : X) : CylinderSpace s X := (⟨0, le_rfl, hs.le⟩,x)

def cylinderEnd (hs : 0 < s) (x : X) : CylinderSpace s X := (⟨s, hs.le, le_rfl⟩,x)

/-- Inclusion of [0,s] × X into [0,s+t] × X. -/
def cylinderLeft (s : ℝ) (ht : 0 < t) (p : CylinderSpace s X) : CylinderSpace (s+t) X :=
  (⟨p.1.val, p.1.property.1, p.1.property.2.trans (le_add_of_nonneg_right ht.le)⟩,p.2)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The second inclusion, using the first spatial coordinate throughout. -/
def cylinderRight (hs : 0 < s) (t : ℝ) (e : X ≃ₜ Y) (p : CylinderSpace t Y) : CylinderSpace (s+t) X :=
  (⟨s + p.1.val, add_nonneg hs.le p.1.property.1, add_le_add_right p.1.property.2 s⟩,e.symm p.2)

theorem continuous_cylinderStart (hs : 0 < s) : Continuous (cylinderStart hs (X := X)) :=
  continuous_const.prodMk continuous_id

theorem continuous_cylinderEnd (hs : 0 < s) : Continuous (cylinderEnd hs (X := X)) :=
  continuous_const.prodMk continuous_id

theorem continuous_cylinderLeft (s : ℝ) (ht : 0 < t) : Continuous (cylinderLeft s ht (X := X)) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem continuous_cylinderRight (hs : 0 < s) (t : ℝ) (e : X ≃ₜ Y) :
    Continuous (cylinderRight hs t e) :=
  ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
    (e.symm.continuous.comp continuous_snd)

variable (hs : 0 < s) (ht : 0 < t) (e : X ≃ₜ Y)

local notation "leftCylinder" => cylinderLeft s ht
local notation "rightCylinder" => cylinderRight hs t e

theorem cylinder_commonBoundary (x : X) : leftCylinder (cylinderEnd hs x) = rightCylinder (cylinderStart ht (e x)) :=
  Prod.ext (Subtype.ext (add_zero s).symm) (e.symm_apply_apply x).symm

/-- The common image consists exactly of the identified endpoint pairs. -/
theorem cylinder_commonBoundary_iff (p : CylinderSpace s X) (q : CylinderSpace t Y) :
    leftCylinder p = rightCylinder q ↔ ∃ x, p = cylinderEnd hs x ∧ q = cylinderStart ht (e x) := by
  constructor
  · intro h
    have htime : p.1.val = s + q.1.val := congrArg (fun z => z.1.val) h
    have hspace : p.2 = e.symm q.2 := congrArg Prod.snd h
    have hp : p.1.val = s := le_antisymm p.1.property.2
      ((le_add_of_nonneg_right q.1.property.1).trans_eq htime.symm)
    have hq : q.1.val = 0 := add_left_cancel (htime.symm.trans (hp.trans (add_zero s).symm))
    exact ⟨p.2, Prod.ext (Subtype.ext hp) rfl,
      Prod.ext (Subtype.ext hq) ((e.apply_symm_apply q.2).symm.trans (congrArg e hspace.symm))⟩
  · rintro ⟨x,rfl,rfl⟩
    exact cylinder_commonBoundary hs ht e x

/-- Retract the whole cylinder onto its first piece. -/
def cylinderToLeft (hs : 0 < s) (t : ℝ) (p : CylinderSpace (s+t) X) : CylinderSpace s X :=
  (⟨min p.1.val s, le_min p.1.property.1 hs.le, min_le_right _ _⟩,p.2)

/-- Retract onto the second piece in its own spatial coordinates. -/
def cylinderToRight (s : ℝ) (ht : 0 < t) (e : X ≃ₜ Y) (p : CylinderSpace (s+t) X) : CylinderSpace t Y :=
  (⟨max (p.1.val - s) 0, le_max_right _ _,
    max_le (sub_le_iff_le_add'.mpr p.1.property.2) ht.le⟩,e p.2)

local notation "l" => cylinderToLeft hs t
local notation "r" => cylinderToRight s ht e

theorem continuous_cylinderToLeft : Continuous (cylinderToLeft hs t (X := X)) :=
  (((continuous_subtype_val.comp continuous_fst).min continuous_const).subtype_mk _).prodMk
    continuous_snd

theorem continuous_cylinderToRight : Continuous (r) :=
  ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).max
    continuous_const).subtype_mk _).prodMk (e.continuous.comp continuous_snd)

omit [TopologicalSpace X] in
theorem cylinderToLeft_left (p : CylinderSpace s X) : l (leftCylinder p) = p :=
  Prod.ext (Subtype.ext (min_eq_left p.1.property.2)) rfl

theorem cylinderToRight_right (p : CylinderSpace t Y) : r (rightCylinder p) = p := by
  refine Prod.ext (Subtype.ext ?_) (e.apply_symm_apply _)
  change max (s + p.1.val - s) 0 = p.1.val
  rw [add_sub_cancel_left, max_eq_left p.1.property.1]

omit [TopologicalSpace X] in
theorem cylinderLeft_image (p : CylinderSpace (s+t) X) (hp : p.1.val ≤ s) : leftCylinder (l p) = p :=
  Prod.ext (Subtype.ext (min_eq_left hp)) rfl

theorem cylinderRight_image (p : CylinderSpace (s+t) X) (hp : s ≤ p.1.val) : rightCylinder (r p) = p := by
  refine Prod.ext (Subtype.ext ?_) (e.symm_apply_apply _)
  change s + max (p.1.val - s) 0 = p.1.val
  rw [max_eq_left (sub_nonneg.mpr hp), add_sub_cancel]

theorem cylinder_cover (p : CylinderSpace (s+t) X) :
    (∃ q, leftCylinder q = p) ∨ (∃ q, rightCylinder q = p) := by
  rcases le_total p.1.val s with hp | hp
  · exact Or.inl ⟨l p, cylinderLeft_image hs ht p hp⟩
  · exact Or.inr ⟨r p, cylinderRight_image hs ht e p hp⟩

variable (u : C(CylinderSpace s X, Z)) (v : C(CylinderSpace t Y, Z))
  (h : ∀ x, u (cylinderEnd hs x) = v (cylinderStart ht (e x)))

include h in
theorem cylinder_agree (p : CylinderSpace (s+t) X) (hp : p.1.val = s) : u (l p) = v (r p) := by
  have hl : l p = cylinderEnd hs p.2 :=
    Prod.ext (Subtype.ext ((min_eq_left hp.le).trans hp)) rfl
  have hr : r p = cylinderStart ht (e p.2) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change max (p.1.val - s) 0 = 0
    rw [hp, sub_self, max_self]
  rw [hl, hr, h]

/-- The continuous map glued from maps agreeing at the gluing locus. -/
def cylinderGlue (h : ∀ x, u (cylinderEnd hs x) = v (cylinderStart ht (e x))) :
    C(CylinderSpace (s+t) X, Z) where
  toFun p := if p.1.val ≤ s then u (l p) else v (r p)
  continuous_toFun := (u.continuous.comp (continuous_cylinderToLeft (t := t) hs)).if_le
    (v.continuous.comp (continuous_cylinderToRight (s := s) ht e))
    (continuous_subtype_val.comp continuous_fst) continuous_const (cylinder_agree hs ht e u v h)

local notation "w" => cylinderGlue hs ht e u v h

theorem cylinderGlue_left (p : CylinderSpace s X) : w (leftCylinder p) = u p := by
  change (if p.1.val ≤ s then u (l (leftCylinder p)) else v (r (leftCylinder p))) = u p
  rw [ite_eq_left p.1.property.2, cylinderToLeft_left]

theorem cylinderGlue_right (p : CylinderSpace t Y) : w (rightCylinder p) = v p := by
  change (if (rightCylinder p).1.val ≤ s then u (l (rightCylinder p)) else v (r (rightCylinder p))) = v p
  split
  · next hp =>
    rw [cylinder_agree hs ht e u v h (rightCylinder p) (le_antisymm hp (le_add_of_nonneg_right p.1.property.1)),
      cylinderToRight_right]
  · rw [cylinderToRight_right]

include h in
/-- The topological pushout property, with no separation assumption on Z. -/
theorem cylinder_pushout :
    ∃! g : C(CylinderSpace (s+t) X, Z), (∀ p, g (leftCylinder p) = u p) ∧ (∀ p, g (rightCylinder p) = v p) := by
  refine ⟨w, ⟨cylinderGlue_left hs ht e u v h, cylinderGlue_right hs ht e u v h⟩, ?_⟩
  intro g hg
  apply ContinuousMap.ext
  intro p
  rcases cylinder_cover hs ht e p with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · rw [hg.1, cylinderGlue_left]
  · rw [hg.2, cylinderGlue_right]

end Wormholes.Spatial.Germ.Cylinder
