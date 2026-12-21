module

public import Wormholes.SourcePathSquare

/-!
# Recovering two comparison paths from their composite

Splitting a path at the midpoint and traversing outwards recovers
the two arms of a homotopy coherent cone for an intersection.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


namespace Halves

def left : C(I,I) where
  toFun t := ⟨(1-t.val)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

def right : C(I,I) where
  toFun t := ⟨(1+t.val)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

theorem left_at_one : left 1 = 0 := Subtype.ext (by change (1-(1:ℝ))/2 = 0; norm_num)
theorem right_at_one : right 1 = 1 := Subtype.ext (by change (1+(1:ℝ))/2 = 1; norm_num)
theorem center : right 0 = left 0 := Subtype.ext (by change (1+(0:ℝ))/2 = (1-0)/2; norm_num)

variable {Y : Type*} [TopologicalSpace Y] {a b m : Y}

theorem recover_left (p : Path m a) (q : Path m b) (t : I) :
    (p.symm.trans q) (left t) = p t := by
  rw [Path.trans_apply,dite_eq_left (by change (1-t.val)/2 ≤ 1/2; linarith [t.property.1])]
  rw [Path.symm_apply,Function.comp_apply]
  apply congrArg p
  apply Subtype.ext
  change 1 - 2 * ((1 - t.val)/2) = t.val
  ring

theorem recover_right (p : Path m a) (q : Path m b) (t : I) :
    (p.symm.trans q) (right t) = q t := by
  by_cases ht : t = 0
  · subst t
    rw [center,recover_left,p.source,q.source]
  have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
  rw [Path.trans_apply,dite_eq_right (by change ¬(1+t.val)/2 ≤ 1/2; linarith)]
  apply congrArg q
  apply Subtype.ext
  change 2 * ((1+t.val)/2) - 1 = t.val
  ring

theorem recover (p : Path m a) (q : Path m b) (r : Path a b)
    (hp : ∀ t, p t = r (left t)) (hq : ∀ t, q t = r (right t)) :
    p.symm.trans q = r := by
  ext t
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.symm_apply,Function.comp_apply,hp]
    apply congrArg r
    apply Subtype.ext
    change (1-(1-2*t.val))/2 = t.val
    ring
  · rw [hq]
    apply congrArg r
    apply Subtype.ext
    change (1+(2*t.val-1))/2 = t.val
    ring

end Halves
end Wormholes.Source.Coherent
