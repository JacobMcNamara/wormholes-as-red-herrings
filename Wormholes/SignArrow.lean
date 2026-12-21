module

public import Wormholes.SignParity

/-!
# Two scalar arrows between any boundaries of equal parity
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

/-- A morphism remembers the allowed parity and its real unit scalar. -/
@[ext] structure Arrow (a b : ℤˣ) where
  same : a = b
  val : ℤˣ

namespace Arrow
variable {a b c d : ℤˣ}

def id (a : ℤˣ) : Arrow a a := ⟨rfl,1⟩
def comp (g : Arrow b c) (f : Arrow a b) : Arrow a c :=
  ⟨f.same.trans g.same, g.val * f.val⟩
def adj (f : Arrow a b) : Arrow b a := ⟨f.same.symm,f.val⟩
def pair (f : Arrow a b) (g : Arrow c d) : Arrow (a*c) (b*d) :=
  ⟨congrArg₂ (· * ·) f.same g.same, f.val * g.val⟩

def equivalence (h : a = b ↔ c = d) (x : ℤˣ) : Arrow a b ≃ Arrow c d where
  toFun f := ⟨h.mp f.same,x*f.val⟩
  invFun f := ⟨h.mpr f.same,x*f.val⟩
  left_inv _ := Arrow.ext (cancel_twice _ _)
  right_inv _ := Arrow.ext (cancel_twice _ _)

def closed (a : ℤˣ) : Arrow a a ≃ ℤˣ where
  toFun f := f.val
  invFun x := ⟨rfl,x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem comp_val (g : Arrow b c) (f : Arrow a b) :
    (g.comp f).val = g.val * f.val := rfl
@[simp] theorem adj_val (f : Arrow a b) : f.adj.val = f.val := rfl
@[simp] theorem id_val (a : ℤˣ) : (id a).val = 1 := rfl
@[simp] theorem pair_val (f : Arrow a b) (g : Arrow c d) :
    (f.pair g).val = f.val * g.val := rfl
@[simp] theorem closed_val (f : Arrow a a) :
    closed a f = f.val := rfl

theorem eq_iff (a b : ℤˣ) : a = b ↔ 1 = b*a := by
  constructor
  · rintro rfl
    exact (Int.units_mul_self a).symm
  · intro h
    calc
      a = 1 * a := (one_mul _).symm
      _ = (b*a) * a := congrArg (· * a) h
      _ = b := by rw [mul_assoc, Int.units_mul_self, mul_one]

theorem star_val (x : ℤˣ) : star x = x := by
  apply Units.ext
  change star (x : ℤ) = (x : ℤ)
  simp

end Arrow

end Wormholes.SignModel
