module

public import Wormholes.PinLoop

/-!
# Reflection and the sign of pairwise gluings
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open PinPoint
open scoped Classical

namespace Pairing

/-- A description of the glued components can start on either side.
All such choices give the same partition function by the cycle calculation. -/
def gluings (pairing₁ pairing₂ : Pairing α) : Set Circles :=
  {c | (∃ w : Walk pairing₁ pairing₂, w.loops = c) ∨ (∃ w : Walk pairing₂ pairing₁, w.loops = c)}

theorem gluings_nonempty (pairing₁ pairing₂ : Pairing α) : (gluings pairing₁ pairing₂).Nonempty := by
  obtain ⟨w⟩ := walk_nonempty pairing₁ pairing₂
  exact ⟨_, Or.inl ⟨w,rfl⟩⟩

theorem partitionSign_gluing {pairing₁ pairing₂ : Pairing α} {c : Circles} (h : c ∈ gluings pairing₁ pairing₂) :
    c.partitionSign = pairing₁.phase * pairing₂.phase := by
  rcases h with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · exact w.partitionSign_loops
  · rw [w.partitionSign_loops, mul_comm]

/-- Choose a representative by the *unordered* pair of presentations,
so reverse reflection gives the same closed multiset. -/
def glue (pairing₁ pairing₂ : Pairing α) : Circles := (gluings_nonempty pairing₁ pairing₂).choose

theorem glue_mem (pairing₁ pairing₂ : Pairing α) : glue pairing₁ pairing₂ ∈ gluings pairing₁ pairing₂ :=
  (gluings_nonempty pairing₁ pairing₂).choose_spec

theorem glue_symm (pairing₁ pairing₂ : Pairing α) : glue pairing₁ pairing₂ = glue pairing₂ pairing₁ := by
  have hs : gluings pairing₁ pairing₂ = gluings pairing₂ pairing₁ := by
    ext c
    exact or_comm
  have choose_eq (s t : Set Circles) (h : s.Nonempty) (k : t.Nonempty)
      (he : s = t) : h.choose = k.choose := by subst t; rfl
  exact choose_eq _ _ _ _ hs

theorem partitionSign_glue (pairing₁ pairing₂ : Pairing α) : (glue pairing₁ pairing₂).partitionSign =
    pairing₁.phase * pairing₂.phase :=
  partitionSign_gluing (glue_mem pairing₁ pairing₂)

end Pairing

/-- A boundary with an even or odd number of points. All choices of
normal and point gauge are included. -/
inductive Boundary where
  | even (n : ℕ) (X : Fin n × Bool → Point)
  | odd (n : ℕ) (X : Option (Fin n × Bool) → Point)

def Boundary.Filling : Boundary → Type
  | .even n _ => Circles × Pairing (Fin n)
  | .odd _ _ => Empty

def Boundary.overlap : (B : Boundary) → B.Filling → B.Filling → Circles
  | .even _ _, (m,p), (n,q) => m * n * p.glue q
  | .odd _ _, e, _ => nomatch e

def Boundary.sign : (B : Boundary) → B.Filling → ℤ
  | .even _ _, (m,p) => m.partitionSign * p.phase
  | .odd _ _, e => nomatch e

theorem Boundary.symm (B : Boundary) (f g : B.Filling) :
    B.overlap f g = B.overlap g f := by
  cases B with
  | odd => exact isEmptyElim (α := Empty) f
  | even =>
    rcases f with ⟨m,p⟩
    rcases g with ⟨n,q⟩
    change m * n * p.glue q = n * m * q.glue p
    rw [mul_comm m n, Pairing.glue_symm]

theorem Boundary.factor (B : Boundary) (f g : B.Filling) :
    (B.overlap f g).partitionSign = B.sign f * B.sign g := by
  cases B with
  | odd => exact isEmptyElim (α := Empty) f
  | even =>
    rcases f with ⟨m,p⟩
    rcases g with ⟨n,q⟩
    change (m * n * p.glue q).partitionSign = m.partitionSign * p.phase * (n.partitionSign * q.phase)
    rw [Circles.partitionSign_mul, Circles.partitionSign_mul, Pairing.partitionSign_glue, mul_mul_mul_comm]

def reflection : ReflectionData Circles Boundary where
  Filling := Boundary.Filling
  overlap := fun {B} => B.overlap
  overlap_star := fun {B} => B.symm

end Wormholes.PinPair
