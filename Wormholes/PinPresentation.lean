module

public import Wormholes.PinPositive
public import Wormholes.PinWalkRotate
public import Wormholes.BordismCollars

/-!
# Gluings by arbitrary alternating cycles in a bordism system
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open TracePairingData PinPoint

universe h v r i
variable {Obj : Type v} {bordisms : Bordisms.{0,v,r} Circles Obj}

/-- Either side may be first without changing the closed multiset. -/
theorem Pairing.glue_walk {α : Type*} [Fintype α] [DecidableEq α] (pairing₁ pairing₂ : Pairing α) :
    ∃ w : Pairing.Walk pairing₁ pairing₂, w.loops = pairing₁.glue pairing₂ := by
  rcases pairing₁.glue_mem pairing₂ with ⟨w,h⟩ | ⟨w,h⟩
  · exact ⟨w,h⟩
  · exact ⟨w.rotate,w.rotate_loops.trans h⟩

/-- All the closed components and any alternating traversal are
permitted. No specific choice of ordering of the circles is required. -/
def Boundary.Joins : (b : Boundary) → b.Filling → b.Filling → Circles → Prop
  | .even _ _, (m,p), (n,q), C => ∃ w : Pairing.Walk p q, C = m * n * w.loops
  | .odd _ _, e, _, _ => nomatch e

theorem Boundary.joins_overlap (b : Boundary) (f g : b.Filling) :
    b.Joins f g (b.overlap f g) := by
  cases b with
  | odd => exact isEmptyElim (α := Empty) f
  | even =>
    rcases f with ⟨m,p⟩
    rcases g with ⟨n,q⟩
    obtain ⟨w,hw⟩ := p.glue_walk q
    exact ⟨w, by rw [hw]; rfl⟩

theorem Boundary.partitionSign_joins {b : Boundary} {f g : b.Filling} {C : Circles}
    (h : b.Joins f g C) : C.partitionSign = b.sign f * b.sign g := by
  cases b with
  | odd => exact isEmptyElim (α := Empty) f
  | even =>
    rcases f with ⟨m,p⟩
    rcases g with ⟨n,q⟩
    change ∃ w : Pairing.Walk p q, C = m * n * w.loops at h
    obtain ⟨w,rfl⟩ := h
    change (m * n * w.loops).partitionSign = m.partitionSign * p.phase * (n.partitionSign * q.phase)
    rw [Circles.partitionSign_mul, Circles.partitionSign_mul, w.partitionSign_loops, mul_mul_mul_comm]

/-- A presentation of the preparations of a proposed source system by
outward intervals and circles. The condition on gluing is a relation on
closed multiset classes, independent of any scalar partition function. -/
structure Presentation (bordisms : Bordisms.{0,v,r} Circles Obj) where
  points : Obj → Boundary
  filling : ∀ {Y}, bordisms.Hom bordisms.empty Y → (points Y).Filling
  joins : ∀ {Y} (f g : bordisms.Hom bordisms.empty Y),
    (points Y).Joins (filling f) (filling g) (bordisms.closed (bordisms.comp (bordisms.dag f) g))

namespace Presentation
variable (R : Presentation bordisms)

def phase {Y} (f : bordisms.Hom bordisms.empty Y) : ℤ := (R.points Y).sign (R.filling f)

include R in
theorem gram {Y} (f g : bordisms.Hom bordisms.empty Y) :
    Circles.ζ (bordisms.closed (bordisms.comp (bordisms.dag f) g)) = (R.phase f : ℂ) * R.phase g := by
  rw [Circles.ζ_apply, Boundary.partitionSign_joins (R.joins f g), Int.cast_mul]
  rfl

def partition : PartitionFunction bordisms.reflection where
  ζ := Circles.ζ
  continuous_ζ := continuous_of_discreteTopology
  reflectionPositive := by
    intro Y c
    let v : ℂ := c.sum fun f a => a * R.phase (Y := Y) f
    have he : (c.sum fun f a => c.sum fun g b =>
        star a * b * Circles.ζ (bordisms.closed (bordisms.comp (bordisms.dag f) g))) = star v * v := by
      unfold v
      simp only [Finsupp.sum, star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      erw [R.gram f g, star_mul, star_intCast]
      ring
    change 0 ≤ (c.sum fun f a => c.sum fun g b =>
      star a * b * Circles.ζ (bordisms.closed (bordisms.comp (bordisms.dag f) g))).re
    rw [he, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

end Presentation

end Wormholes.PinPair
