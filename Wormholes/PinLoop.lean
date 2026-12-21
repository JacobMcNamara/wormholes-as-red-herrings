module

public import Wormholes.PinCircles
public import Wormholes.PinPairHolonomy
public import Wormholes.PinPoint

/-!
# Transport around every alternating circle and the overlap sign
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open PinPoint
open scoped ComplexConjugate Classical

namespace Pairing.Walk

variable {pairing₁ pairing₂ : Pairing α} (w : Walk pairing₁ pairing₂)

/-- The transport after normalization of the frames on two successive edges. -/
def edge (i : α) : ℤˣ :=
  pairing₁.weight (w.leftReindex (i,false)) * pairing₂.weight (w.rightReindex (i,false))

def hol (c : CycleIndex w.step) : ℤˣ := ∏ i ∈ cycleBlock w.step c, w.edge i

/-- The closed components include every loop, including a circle
formed by a single interval paired with its reflected copy. -/
def loops : Circles :=
  Multiplicative.ofAdd (Finset.univ.val.map w.hol)

/-- Compose the parallel transport on an outgoing interval and the
transport on the next interval reflected using the Hermitian structure ρ. -/
def stepLift (X : α × Bool → Point) (i : α) : ℂ :=
  let a := X (w.leftReindex (i,false))
  let b := X (w.leftReindex (i,true))
  let d := X (w.rightReindex (i,false))
  let e := X (w.rightReindex (i,true))
  let s := liftSign a b (pairing₁.weight (w.leftReindex (i,false)))
  let t := liftSign d e (pairing₂.weight (w.rightReindex (i,false)))
  s * ((rhoLabel e)⁻¹ * (gauge d * gauge e) * conj t * rhoLabel d)

omit [Fintype α] [DecidableEq α] in
theorem stepLift_eq (X : α × Bool → Point) (i : α) :
    w.stepLift X i =
      axis (X (w.leftReindex (w.step i,false))) / axis (X (w.leftReindex (i,false))) *
      ((w.edge i : ℤ) : ℂ) := by
  unfold stepLift edge
  dsimp only
  rw [interval_dagger _ _ _ (liftSign_sq _ _ _), w.meet, w.next, liftSign_step]

/-- The changing frames telescope around each closed component. -/
theorem hol_eq (X : α × Bool → Point) (c : CycleIndex w.step) :
    ∏ i ∈ cycleBlock w.step c, w.stepLift X i = ((w.hol c : ℤ) : ℂ) := by
  let f := fun i => axis (X (w.leftReindex (i,false)))
  have hf : ∏ i ∈ cycleBlock w.step c, f (w.step i) =
      ∏ i ∈ cycleBlock w.step c, f i := by
    have h := Finset.prod_map (cycleBlock w.step c) w.step.toEmbedding f
    rw [cycleBlock_map] at h
    exact h.symm
  have hne : ∏ i ∈ cycleBlock w.step c, f i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => axis_ne _
  simp only [stepLift_eq, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  change ((∏ i ∈ cycleBlock w.step c, f (w.step i)) /
    (∏ i ∈ cycleBlock w.step c, f i)) * _ = _
  rw [hf, div_self hne, one_mul, hol, Units.coe_prod, Int.cast_prod]

/-- The gluing amplitude is independent of the alternating enumeration.
It splits into one integer depending on each filling separately. -/
theorem partitionSign_loops : Circles.partitionSign w.loops = pairing₁.phase * pairing₂.phase := by
  rw [← value_signed w.left, ← value_signed w.right,
    value_alternating pairing₁ pairing₂ w.leftReindex w.rightReindex w.step w.meet w.next, cycle_factorization]
  change ((Finset.univ.val.map w.hol).map (fun s : ℤˣ => -(s : ℤ))).prod = _
  rw [Multiset.map_map, Finset.prod_map_val]
  simp only [Function.comp_apply, hol, Units.coe_prod, edge]

end Pairing.Walk

end Wormholes.PinPair
