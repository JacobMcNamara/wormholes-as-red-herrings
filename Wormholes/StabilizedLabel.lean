module

public import Wormholes.PinPointCover
public import Wormholes.PinTransport
public import Wormholes.SignLabels

/-!
# Sign coordinates on the isomorphisms of pin points
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
open scoped ComplexConjugate

def xFlag (A : Point) : ℤˣ := if A.negativeGauge then -1 else 1
def dFlag (A : Point) : ℤˣ := if A.negativeNormal then -1 else 1

@[simp] theorem xFlag_cast (A : Point) : ((xFlag A : ℤ) : ℂ) = gauge A := by
  rcases A with ⟨x,d⟩
  cases x <;> simp [xFlag, PinPoint.gauge, PinPoint.sign]

@[simp] theorem dFlag_cast (A : Point) : ((dFlag A : ℤ) : ℂ) = normal A := by
  rcases A with ⟨x,d⟩
  cases d <;> simp [dFlag, PinPoint.normal, PinPoint.sign]

@[simp] theorem xFlag_bar (A : Point) : xFlag (bar A) = -xFlag A := by
  rcases A with ⟨x,d⟩
  cases x <;> simp [xFlag, PinPoint.bar]

@[simp] theorem dFlag_bar (A : Point) : dFlag (bar A) = dFlag A := rfl
@[simp] theorem xFlag_dual (A : Point) : xFlag (dual A) = xFlag A := rfl

@[simp] theorem dFlag_dual (A : Point) : dFlag (dual A) = -dFlag A := by
  rcases A with ⟨x,d⟩
  cases d <;> simp [dFlag, PinPoint.dual]

/-- The point-isomorphism label in coordinates with the chosen normal axes. -/
def isoSignLabel (A B : Point) (s : ℤˣ) : ℂ := axis B * (s : ℤ) / axis A

theorem isoSignLabel_sq (A B : Point) (s : ℤˣ) :
    isoSignLabel A B s ^ 2 = normal A * normal B := by
  have hs : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [isoSignLabel, div_pow, mul_pow, axis_sq, hs, axis_sq, mul_one]
  have ha : normal A ≠ 0 := by rw [← axis_sq]; exact pow_ne_zero _ (axis_ne _)
  apply (div_eq_iff ha).mpr
  calc
    normal B = normal A ^ 2 * normal B := by rw [normal_sq, one_mul]
    _ = _ := by ring

theorem isoSignLabel_injective (A B : Point) : Function.Injective (isoSignLabel A B) := by
  intro s t h
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  exact mul_left_cancel₀ (axis_ne B) ((div_left_inj₀ (axis_ne A)).mp h)

theorem isoSignLabel_surjective (A B : Point) (f : Iso A B) :
    ∃ s : ℤˣ, isoSignLabel A B s = f.label := by
  have h : isoSignLabel A B 1 ^ 2 = f.label ^ 2 :=
    (isoSignLabel_sq A B 1).trans f.sq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1,h⟩
  · refine ⟨-1,?_⟩
    rw [show isoSignLabel A B (-1) = -isoSignLabel A B 1 by
      simp [isoSignLabel, neg_div], h, neg_neg]

/-- The two signs parametrize exactly the two lifts between any two pin points. -/
def signedIso (A B : Point) : ℤˣ ≃ Iso A B :=
  Equiv.ofBijective (fun s => ⟨isoSignLabel A B s, isoSignLabel_sq A B s⟩) ⟨
    fun _ _ h => isoSignLabel_injective A B (congrArg Iso.label h),
    fun f => by
      obtain ⟨s,hs⟩ := isoSignLabel_surjective A B f
      exact ⟨s,Iso.ext hs⟩⟩

@[simp] theorem signedIso_label (A B : Point) (s : ℤˣ) :
    (signedIso A B s).label = axis B * (s : ℤ) / axis A := rfl

@[simp] theorem signedIso_one (A : Point) : signedIso A A 1 = ident A := by
  apply Iso.ext
  simp

theorem signedIso_comp (A B C : Point) (t s : ℤˣ) :
    comp (signedIso B C t) (signedIso A B s) = signedIso A C (t * s) := by
  apply Iso.ext
  simp only [comp_label, signedIso_label, Units.val_mul, Int.cast_mul]
  field_simp

theorem signedIso_inv (A B : Point) (s : ℤˣ) :
    inv (signedIso A B s) = signedIso B A s := by
  have hc : comp (signedIso B A s) (signedIso A B s) = ident A := by
    rw [signedIso_comp, Int.units_mul_self, signedIso_one]
  have h := congrArg (fun z : Iso A A => comp z (inv (signedIso A B s))) hc
  rw [← comp_assoc, comp_inv, comp_ident, ident_comp] at h
  exact h.symm

end Wormholes.PinPair
