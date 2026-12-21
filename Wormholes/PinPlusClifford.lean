module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Two simultaneous π rotations in a positive real Clifford algebra

For a unit normal and three unit determinant axes the product
`(n a) (b c)` is an involution in the spin group. Its opposite lift
is also an involution. Composing with the inverse of that opposite
lift gives the nontrivial central scalar.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive convention: a unit vector squares to one. -/
def form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    QuadraticForm ℝ E := LinearMap.BilinMap.toQuadraticMap (innerₗ E)

theorem form_apply (x : E) : form E x = inner ℝ x x := rfl

theorem vector_sq {x : E} (hx : inner ℝ x x = 1) :
    ι (form E) x * ι (form E) x = 1 := by
  rw [ι_sq_scalar, form_apply, hx, map_one]

theorem vector_swap {x y : E} (h : inner ℝ x y = 0) :
    ι (form E) y * ι (form E) x = -(ι (form E) x * ι (form E) y) := by
  rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, QuadraticMap.polar]
  simp only [form_apply, inner_add_left, inner_add_right, real_inner_comm x y, h,
    zero_add, add_zero, add_sub_cancel_left, sub_self, map_zero]

/-- The spin lift in the oriented plane of the two arguments. -/
def cliffordProduct (x y : E) : CliffordAlgebra (form E) := ι (form E) x * ι (form E) y

theorem cliffordProduct_reverse {x y : E} (h : inner ℝ x y = 0) :
    reverse (cliffordProduct x y) = -cliffordProduct x y := by
  rw [cliffordProduct, reverse.map_mul, reverse_ι, reverse_ι, vector_swap h]

theorem cliffordProduct_sq {x y : E} (hx : inner ℝ x x = 1) (hy : inner ℝ y y = 1)
    (h : inner ℝ x y = 0) : cliffordProduct x y * cliffordProduct x y = -1 := by
  rw [cliffordProduct, mul_assoc, ← mul_assoc (ι _ y) (ι _ x), vector_swap h,
    neg_mul, mul_neg, mul_assoc (ι _ x), vector_sq hy, mul_one, vector_sq hx]

private theorem vector_comm_cliffordProduct {x y z : E}
    (h : inner ℝ x z = 0) (k : inner ℝ y z = 0) :
    ι (form E) z * cliffordProduct x y = cliffordProduct x y * ι (form E) z := by
  rw [cliffordProduct, ← mul_assoc, vector_swap h, neg_mul, mul_assoc, vector_swap k,
    mul_neg, neg_neg, mul_assoc]

theorem cliffordProduct_comm {n a b c : E}
    (hnb : inner ℝ n b = 0) (hnc : inner ℝ n c = 0)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) :
    cliffordProduct b c * cliffordProduct n a = cliffordProduct n a * cliffordProduct b c := by
  change ι (form E) b * ι (form E) c * cliffordProduct n a = cliffordProduct n a * (ι (form E) b * ι (form E) c)
  rw [mul_assoc, vector_comm_cliffordProduct hnc hac, ← mul_assoc,
    vector_comm_cliffordProduct hnb hab, mul_assoc]

private def vectorUnit (x : E) (hx : inner ℝ x x = 1) : (CliffordAlgebra (form E))ˣ :=
  ⟨ι _ x, ι _ x, vector_sq hx, vector_sq hx⟩

theorem cliffordProduct_mem_spin {x y : E} (hx : inner ℝ x x = 1) (hy : inner ℝ y y = 1) :
    cliffordProduct x y ∈ spinGroup (form E) := by
  refine spinGroup.mem_iff.mpr ⟨?_, ι_mul_ι_mem_evenOdd_zero _ _ _⟩
  refine (pinGroup.units_mem_iff (x := vectorUnit x hx * vectorUnit y hy)).mpr ⟨?_, ?_⟩
  · exact (lipschitzGroup _).mul_mem (Subgroup.subset_closure ⟨x, rfl⟩)
      (Subgroup.subset_closure ⟨y, rfl⟩)
  · change star (cliffordProduct x y) * cliffordProduct x y = 1 ∧ cliffordProduct x y * star
      (cliffordProduct x y) = 1
    rw [cliffordProduct, star_mul, star_ι, star_ι, neg_mul_neg]
    constructor
    · rw [mul_assoc, ← mul_assoc (ι _ x), vector_sq hx, one_mul, vector_sq hy]
    · rw [mul_assoc, ← mul_assoc (ι _ y), vector_sq hy, one_mul, vector_sq hx]

/-- The four axes of the rotation. No restriction on the orthogonal complement is needed. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  normal : E
  firstAxis : E
  secondAxis : E
  thirdAxis : E
  nn : inner ℝ normal normal = 1
  aa : inner ℝ firstAxis firstAxis = 1
  bb : inner ℝ secondAxis secondAxis = 1
  cc : inner ℝ thirdAxis thirdAxis = 1
  na : inner ℝ normal firstAxis = 0
  nb : inner ℝ normal secondAxis = 0
  nc : inner ℝ normal thirdAxis = 0
  ab : inner ℝ firstAxis secondAxis = 0
  ac : inner ℝ firstAxis thirdAxis = 0
  bc : inner ℝ secondAxis thirdAxis = 0

namespace Frame
variable (p : Frame E)

def rotation : CliffordAlgebra (form E) := cliffordProduct p.normal p.firstAxis * cliffordProduct p.secondAxis
    p.thirdAxis

theorem first_sq : cliffordProduct p.normal p.firstAxis * cliffordProduct p.normal p.firstAxis = -1 :=
    cliffordProduct_sq p.nn p.aa p.na
theorem second_sq : cliffordProduct p.secondAxis p.thirdAxis * cliffordProduct p.secondAxis p.thirdAxis =
    -1 := cliffordProduct_sq p.bb p.cc p.bc
theorem commute : cliffordProduct p.secondAxis p.thirdAxis * cliffordProduct p.normal p.firstAxis = p.rotation :=
  cliffordProduct_comm p.nb p.nc p.ab p.ac

theorem rotation_mem_spin : p.rotation ∈ spinGroup (form E) :=
  (spinGroup _).mul_mem (cliffordProduct_mem_spin p.nn p.aa) (cliffordProduct_mem_spin p.bb p.cc)

theorem rotation_sq : p.rotation * p.rotation = 1 := by
  rw [rotation, mul_assoc, ← mul_assoc (cliffordProduct p.secondAxis p.thirdAxis)
    (cliffordProduct p.normal p.firstAxis), p.commute,
    rotation, mul_assoc (cliffordProduct p.normal p.firstAxis) (cliffordProduct p.secondAxis p.thirdAxis),
      p.second_sq, mul_neg_one,
    mul_neg, p.first_sq, neg_neg]

theorem rotation_reverse : reverse p.rotation = p.rotation := by
  rw [rotation, reverse.map_mul, cliffordProduct_reverse p.na, cliffordProduct_reverse p.bc, neg_mul_neg]
  exact p.commute

theorem opposite_sq : (-p.rotation) * (-p.rotation) = 1 := by
  rw [neg_mul_neg, p.rotation_sq]

theorem opposite_reverse : reverse (-p.rotation) = -p.rotation := by
  rw [map_neg, p.rotation_reverse]

theorem dual_composite : reverse (-p.rotation) * p.rotation = -1 := by
  rw [p.opposite_reverse, neg_mul, p.rotation_sq]

theorem dual_composite_ne_one : reverse (-p.rotation) * p.rotation ≠ 1 := by
  rw [p.dual_composite]
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simpa only [map_neg, map_one] using (algebraMap ℝ (CliffordAlgebra (form E))).injective.ne h

/-- The lift acts trivially on every direction perpendicular to all four axes. -/
theorem rotation_fixed (v : E) (hn : inner ℝ p.normal v = 0) (ha : inner ℝ p.firstAxis v = 0)
    (hb : inner ℝ p.secondAxis v = 0) (hc : inner ℝ p.thirdAxis v = 0) :
    p.rotation * ι (form E) v * reverse p.rotation = ι (form E) v := by
  have h : p.rotation * ι (form E) v = ι (form E) v * p.rotation := by
    rw [rotation, mul_assoc, ← vector_comm_cliffordProduct hb hc, ← mul_assoc, ← vector_comm_cliffordProduct
      hn ha,
      mul_assoc]
  rw [h, p.rotation_reverse, mul_assoc, p.rotation_sq, mul_one]

private theorem reverse_axis {x y v w : E}
    (hr : p.rotation = cliffordProduct x y * cliffordProduct v w)
    (h : inner ℝ x y = 0) (hv : inner ℝ x v = 0) (hw : inner ℝ x w = 0) :
    p.rotation * ι (form E) x * reverse p.rotation = ι (form E) (-x) := by
  have hxy : cliffordProduct x y * ι (form E) x = -(ι (form E) x * cliffordProduct x y) := by
    rw [cliffordProduct, mul_assoc, vector_swap h, mul_neg]
  have hcomm := vector_comm_cliffordProduct ((real_inner_comm x v).trans hv)
    ((real_inner_comm x w).trans hw)
  have hx : p.rotation * ι (form E) x = -(ι (form E) x * p.rotation) := by
    rw [hr, mul_assoc, ← hcomm, ← mul_assoc, hxy, neg_mul, mul_assoc]
  rw [hx, p.rotation_reverse, neg_mul, mul_assoc, p.rotation_sq, mul_one, map_neg]

/-- Conjugation reverses all four axes. -/
theorem rotation_axes :
    ∀ v ∈ ({p.normal, p.firstAxis, p.secondAxis, p.thirdAxis} : Set E),
      p.rotation * ι (form E) v * reverse p.rotation = ι (form E) (-v) := by
  have h : cliffordProduct p.firstAxis p.normal * cliffordProduct p.thirdAxis p.secondAxis = p.rotation := by
    rw [show cliffordProduct p.firstAxis p.normal = -cliffordProduct p.normal p.firstAxis from vector_swap p.na,
      show cliffordProduct p.thirdAxis p.secondAxis = -cliffordProduct p.secondAxis
        p.thirdAxis from vector_swap p.bc, neg_mul_neg]
    rfl
  have k : cliffordProduct p.thirdAxis p.secondAxis * cliffordProduct p.firstAxis p.normal = p.rotation := by
    rw [show cliffordProduct p.firstAxis p.normal = -cliffordProduct p.normal p.firstAxis from vector_swap p.na,
      show cliffordProduct p.thirdAxis p.secondAxis = -cliffordProduct p.secondAxis
        p.thirdAxis from vector_swap p.bc, neg_mul_neg, p.commute]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact p.reverse_axis rfl p.na p.nb p.nc
  · exact p.reverse_axis h.symm ((real_inner_comm _ _).trans p.na) p.ac p.ab
  · exact p.reverse_axis p.commute.symm p.bc ((real_inner_comm _ _).trans p.nb)
      ((real_inner_comm _ _).trans p.ab)
  · exact p.reverse_axis k.symm ((real_inner_comm _ _).trans p.bc)
      ((real_inner_comm _ _).trans p.ac) ((real_inner_comm _ _).trans p.nc)

/-- The two elements considered inside Mathlib's actual spin group. -/
def lift : spinGroup (form E) := ⟨p.rotation, p.rotation_mem_spin⟩

def opposite : spinGroup (form E) :=
  ⟨-p.rotation, by
    have h := (spinGroup _).mul_mem (cliffordProduct_mem_spin p.aa p.nn) (cliffordProduct_mem_spin p.bb p.cc)
    rw [show cliffordProduct p.firstAxis p.normal = -cliffordProduct p.normal p.firstAxis from vector_swap
      p.na, neg_mul] at h
    exact h⟩

theorem lift_mul_self : p.lift * p.lift = 1 := Subtype.ext p.rotation_sq
theorem opposite_mul_self : p.opposite * p.opposite = 1 := Subtype.ext p.opposite_sq

theorem opposite_inv : p.opposite⁻¹ = p.opposite :=
  inv_eq_of_mul_eq_one_right p.opposite_mul_self

theorem opposite_inv_mul_lift :
    (↑(p.opposite⁻¹ * p.lift) : CliffordAlgebra (form E)) = -1 := by
  rw [p.opposite_inv]
  change -p.rotation * p.rotation = -1
  rw [neg_mul, p.rotation_sq]

end Frame

section Stabilization
variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- At one point put the three copies of the determinant line in orthogonal
summands. The calculation works for any real inner product space `L`
with a chosen unit vector. -/
abbrev Stabilized (V L : Type*) := WithLp 2 (V × WithLp 2 (L × WithLp 2 (L × L)))

def left {X Y : Type*} [Zero Y] (x : X) : WithLp 2 (X × Y) := WithLp.toLp 2 (x, 0)
def right {X Y : Type*} [Zero X] (y : Y) : WithLp 2 (X × Y) := WithLp.toLp 2 (0, y)

private theorem left_neg {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (x : X) :
    left (-x) = -(left x : WithLp 2 (X × Y)) := by
  rw [left, left, ← WithLp.toLp_neg]
  simp

private theorem right_neg {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (y : Y) :
    right (-y) = -(right y : WithLp 2 (X × Y)) := by
  rw [right, right, ← WithLp.toLp_neg]
  simp

def stabilizedFrame (n : V) (unitVector : L) (hn : ‖n‖ = 1) (hd : ‖unitVector‖ = 1) :
    Frame (Stabilized V L) where
  normal := left n
  firstAxis := right (left unitVector)
  secondAxis := right (right (left unitVector))
  thirdAxis := right (right (right unitVector))
  nn := by simp only [left, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq n, hn, one_pow, inner_zero_left, add_zero]
  aa := by simp only [left, right, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq unitVector, hd, one_pow, inner_zero_left, zero_add, add_zero]
  bb := by simp only [left, right, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq unitVector, hd, one_pow, inner_zero_left, zero_add, add_zero]
  cc := by simp only [right, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq unitVector, hd, one_pow, inner_zero_left, zero_add]
  na := by simp [left, right]
  nb := by simp [left, right]
  nc := by simp [left, right]
  ab := by simp [left, right]
  ac := by simp [left, right]
  bc := by simp [left, right]

/-- The product in the order normal, first, second and third determinant axes. -/
def rho (n : V) (unitVector : L) : CliffordAlgebra (form (Stabilized V L)) :=
  cliffordProduct (left n) (right (left unitVector)) * cliffordProduct (right (right (left unitVector)))
    (right (right (right unitVector)))

variable (n : V) (unitVector : L)

theorem rho_neg_normal : rho (-n) unitVector = -rho n unitVector := by
  simp only [rho, cliffordProduct, left_neg, map_neg, neg_mul]

theorem rho_neg_det : rho n (-unitVector) = -rho n unitVector := by
  simp only [rho, cliffordProduct, left_neg, right_neg, map_neg, neg_mul, mul_neg, neg_neg]

theorem rho_neg_both : rho (-n) (-unitVector) = rho n unitVector := by
  rw [rho_neg_normal, rho_neg_det, neg_neg]

variable (hn : ‖n‖ = 1) (hd : ‖unitVector‖ = 1)
include hn hd

theorem rho_mem_spin : rho n unitVector ∈ spinGroup (form (Stabilized V L)) :=
  (stabilizedFrame n unitVector hn hd).rotation_mem_spin

theorem rho_sq : rho n unitVector * rho n unitVector = 1 :=
  (stabilizedFrame n unitVector hn hd).rotation_sq

theorem rho_reverse : reverse (rho n unitVector) = rho n unitVector :=
  (stabilizedFrame n unitVector hn hd).rotation_reverse

/-- Changing both normal and orientation gives the same lift. -/
theorem rho_both_mul_rho : rho (-n) (-unitVector) * rho n unitVector = 1 := by
  rw [rho_neg_both, rho_sq n unitVector hn hd]

/-- Composing ρ with the inverse dual of ρ on the conjugate gives the central sign. -/
theorem reverse_rho_mul_rho : reverse (rho n (-unitVector)) * rho n unitVector = -1 := by
  rw [rho_neg_det]
  exact (stabilizedFrame n unitVector hn hd).dual_composite

theorem reverse_rho_ne_rho_both :
    reverse (rho n (-unitVector)) * rho n unitVector ≠ rho (-n) (-unitVector) * rho n unitVector := by
  rw [rho_neg_det, rho_both_mul_rho n unitVector hn hd]
  exact (stabilizedFrame n unitVector hn hd).dual_composite_ne_one

end Stabilization
end Wormholes.PinPlus
