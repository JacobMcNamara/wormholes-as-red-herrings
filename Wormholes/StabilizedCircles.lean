module

public import Wormholes.StabilizedJoins
public import Wormholes.PinCircles

/-!
# Circle holonomy in the kernel of the stabilized frame cover
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped Classical

abbrev Holonomy := {q : FrameLifts // project q = (false,false)}

@[simp] theorem project_central (s : ℤˣ) : project (central s) = (false,false) := by
  obtain rfl|rfl := Int.units_eq_one_or s <;> decide

def holonomy : ℤˣ ≃ Holonomy :=
  Equiv.ofBijective (fun s => ⟨central s,project_central s⟩)
    ⟨fun _ _ h => central_injective (congrArg Subtype.val h),by
      rintro ⟨q,hq⟩
      have he := (project_fiber q 1).mp (hq.trans project_one.symm)
      rcases he with he|he
      · exact ⟨1,Subtype.ext (central_one.trans he.symm)⟩
      · exact ⟨-1,Subtype.ext (central_neg_one.trans (by simpa using he.symm))⟩⟩

theorem central_inverse (s : ℤˣ) : (central s)⁻¹ = central s := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← central_mul,Int.units_mul_self,central_one]

theorem holonomy_inverse (q : Holonomy) : (q.val)⁻¹ = q.val := by
  obtain ⟨s,rfl⟩ := holonomy.surjective q
  exact central_inverse s

theorem holonomy_conjugate (q : Holonomy) (g : FrameLifts) : g * q.val * g⁻¹ = q.val := by
  obtain ⟨s,rfl⟩ := holonomy.surjective q
  change g * central s * g⁻¹ = central s
  rw [← central_comm, mul_assoc,mul_inv_cancel,mul_one]

def circleEquiv : Circles ≃ Multiset Holonomy where
  toFun c := (Multiplicative.toAdd c : Multiset ℤˣ).map holonomy
  invFun c := Multiplicative.ofAdd (c.map holonomy.symm)
  left_inv c := by
    change Multiplicative.ofAdd (((Multiplicative.toAdd c : Multiset ℤˣ).map
      holonomy).map holonomy.symm) = c
    simp [Multiset.map_map]
    rfl
  right_inv c := by
    change (c.map holonomy.symm).map holonomy = c
    simp [Multiset.map_map]

@[simp] theorem circle_one : circleEquiv 1 = 0 := rfl

@[simp] theorem circle_mul (c d : Circles) :
    circleEquiv (c*d) = circleEquiv c + circleEquiv d := by
  exact Multiset.map_add _ _ _

@[simp] theorem circle_single (s : ℤˣ) :
    circleEquiv (Circles.single s) = {holonomy s} := rfl

end Wormholes.PinPair.Stable
