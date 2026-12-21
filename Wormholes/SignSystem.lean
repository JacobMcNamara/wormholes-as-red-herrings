module

public import Wormholes.SignKetBordism
public import Wormholes.BordismCollars

/-!
# The signed category, its dagger, ordinary traces, and cuts
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData
open SignedPoints

/-- In this abstract system a morphism is specified by a boundary parity
match and a single sign. It is a test of the categorical hypotheses,
with no interpretation as a diffeomorphism class assumed. -/
def sys : Bordisms ℤˣ SignedPoints where
  Hom := SignedPoints.Hom
  empty := SignedPoints.empty
  disj := SignedPoints.sum
  bar := SignedPoints.bar
  comp := Arrow.comp
  dag := Arrow.adj
  pair := @SignedPoints.pair
  ketBordism := SignedPoints.ketBordism
  closed := Arrow.closed _
  bordismTrace := Arrow.val
  assoc _ _ _ := Arrow.ext (mul_assoc _ _ _)
  invol _ := rfl
  reverse _ _ := Arrow.ext (mul_comm _ _)
  closed_comp _ _ := rfl
  closed_dag f := (Arrow.star_val f.val).symm
  unit_in _ := Arrow.ext (one_mul _)
  interchange _ _ _ _ := Arrow.ext (mul_mul_mul_comm _ _ _ _)
  dag_pair _ _ := rfl
  bordismTrace_empty _ := rfl
  bordismTrace_pair _ _ := rfl
  cyclic _ _ := mul_comm _ _
  ketBordism_pairing := by
    intro A B f g
    change A.ketSign * f.val * (A.ketSign * g.val) = f.val * g.val
    rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]

def cylinders : sys.Cylinders where
  atTime A _ _ := Arrow.id A.paritySign
  append _ _ _ _ _ := Arrow.ext (one_mul _).symm
  reflect _ _ _ := rfl
  union _ _ _ _ := Arrow.ext (one_mul _).symm
  cut := by
    intro A B f
    exact ⟨1,one_pos,f, Arrow.ext (one_mul _)⟩

theorem cyl_eq (A : SignedPoints) (t : ℝ) : cylinders.cyl A t = Arrow.id A.paritySign := by
  unfold Bordisms.Cylinders.cyl
  split <;> rfl

theorem thermal : cylinders.Thermal := by
  intro A
  simp only [cyl_eq]
  exact continuousOn_const

def conjData : Bordisms.Conjugation cylinders where
  conj := @SignedPoints.conjugate
  cylinder := by
    intro A s hs
    apply Arrow.ext
    change A.ketSign * A.ketSign * 1 = 1
    rw [Int.units_mul_self, one_mul]
  natural := by
    intro A B C D f g b
    apply Arrow.ext
    change (g.val * (A.ketSign * B.ketSign * f.val)) * (B.ketSign * b.val) =
      A.ketSign * (g.val * b.val * f.val)
    calc
      _ = B.ketSign * B.ketSign * (A.ketSign * (g.val * b.val * f.val)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]

abbrev ketBordisms := cylinders.ketBordisms thermal conjData

theorem conj_comp {A B C : SignedPoints} (g : sys.Hom B C) (f : sys.Hom A B) :
    conjData.conj (sys.comp g f) = sys.comp (conjData.conj g) (conjData.conj f) := by
  apply Arrow.ext
  change A.ketSign * C.ketSign * (g.val * f.val) = (B.ketSign * C.ketSign * g.val) * (A.ketSign * B.ketSign
    * f.val)
  symm
  calc
    _ = B.ketSign * B.ketSign * (A.ketSign * C.ketSign * (g.val * f.val)) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, one_mul]

end Wormholes.SignModel
