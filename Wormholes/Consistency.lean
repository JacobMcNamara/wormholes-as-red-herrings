module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Wormholes.GluingElementsUnitary
public import Wormholes.BordismAxioms
public import Wormholes.BordismContinuity

/-!
# An example satisfying the abstract bordism hypotheses

The groupoid has a single object with automorphism group {±1}².
The twist θ changes both signs. The bordisms between any two
boundaries are parametrized by a real number s. Both composition
and disjoint union add these numbers. Each boundary component
contributes t to the parameter of C_B(t). Set ζ(s) = exp(−s).

The signs act trivially on the bordisms and the Gram matrices in
Axiom 4.5 have rank at most one. This tests the compatibility of
the axioms, including the equations for ρ and θ. It gives neither
an odd state nor a geometric construction from an 𝓧.
-/

@[expose] public noncomputable section

namespace Wormholes.Consistency

open CategoryTheory Spatial

abbrev SignGroup := ℤˣ × ℤˣ
abbrev Label := SingleObj SignGroup

/-- Both functors exchange the two signs. -/
def flip : Label ⥤ Label where
  obj := id
  map f := Prod.swap f
  map_id _ := rfl
  map_comp _ _ := rfl

def sign (g : SignGroup) : 𝟭 Label ≅ 𝟭 Label :=
  NatIso.ofComponents (fun X => asIso (show X ⟶ X from g)) (by
    intro X Y f
    exact mul_comm g f)

/-- Composing ρ with ρ at the conjugate dual gives the identity.
Composing with the inverse dual of ρ at the conjugate exchanges
the signs, giving a nontrivial twist. -/
def labels : Boundary.HermitianData Label where
  bar := flip
  reverseArrowOfTime := flip
  twistIso := sign (-1, -1)
  rho := sign (-1, 1)
  bar_sq := rfl
  reverseArrowOfTime_sq := rfl
  inverseDualCompRho_eq_twist _ := by
    change ((1, -1) : SignGroup) * (-1, 1) = 1 * (1 * (-1, -1))
    simp

theorem twist_ne_id (X : Label) : labels.twistIso.hom.app X ≠ 𝟙 X := by
  change ((-1, -1) : SignGroup) ≠ 1
  decide

theorem conjugates : labels.ConjugatesRho rfl := by
  intro X
  change ((1, -1) : SignGroup) * (-1, -1) = 1 * (-1, 1)
  exact (by decide : ((1, -1) : SignGroup) * (-1, -1) = 1 * (-1, 1))

open Spatial.Germ.Outward BoundaryFunctor

abbrev Bdy := Boundary.{0} Label

/-- A marked preparation on any boundary carries just one real number.
Every relabeling acts trivially. -/
abbrev weights : Bdy ⥤ Type where
  obj _ := ℝ
  map _ := 𝟙 ℝ

def disjoint : Tensor weights where
  pair x y := (x : ℝ) + y
  natural _ _ _ _ := rfl
  empty := (0 : ℝ)
  unit x := (zero_add (x : ℝ)).symm
  symm x y := add_comm (x : ℝ) y
  assoc x y z := add_assoc (x : ℝ) y z

def pairGluing : PairGluing labels disjoint where
  gluePair _ _ x := x
  zero _ := rfl
  natural _ _ _ := rfl
  reverse _ _ _ := rfl
  iterate _ _ _ _ := rfl
  disjoint _ _ := rfl

def reflection : Reflection weights (Boundary.map labels.bar) :=
  Reflection.ofConj labels (𝟙 weights) (fun _ _ => rfl)

/-- All four geometric operations and the compatibility conditions. -/
def system : UnitaryBordism (projection weights) labels :=
  pairGluing.unitary reflection rfl conjugates (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

local notation "o" => Boundary.empty Label
local notation "b" => Functor.obj (Boundary.map labels.bar)

/-- Parametrize each space of arrows by its weight. -/
def arrow (A B : Bdy) : ℝ ≃ BordismIsoClass (projection weights) labels A B :=
  outgoingClassEquiv weights (B.sum (labels.dual A))

theorem compose (A B X : Bdy) (s t : ℝ) :
    system.gluing.compose (arrow B X t) (arrow A B s) = arrow A X (s + t) :=
  pairGluing.compose_outgoingClassEquiv (A := A) (B := B) (X := X) t s

theorem adjoint (A B : Bdy) (s : ℝ) :
    dagger labels system.hermitianLaws system.regionConjugation (arrow A B s) = arrow B A s := by
  rw [dagger_eq]
  change relabelBoundary _ (reflection.regionConjugation.conj (outgoingClassEquiv weights _ s)) = _
  rw [reflection.conj_outgoingClassEquiv, outgoingClassEquiv_natural]
  rfl

theorem tensor (A B : Bdy) (s t : ℝ) :
    system.union.tensor labels (arrow A A s) (arrow B B t) =
      arrow (A.sum B) (A.sum B) (s + t) := by
  unfold Union.tensor arrow
  change relabelBoundary _ (disjoint.union.pair _ _) = _
  rw [disjoint.pair_outgoingClassEquiv, outgoingClassEquiv_natural]
  rfl

/-- Each boundary component contributes its elapsed time. -/
def duration (A : Bdy) (t : ℝ) := (Nat.card A.Index : ℝ) * t

def cylinders : system.Cylinders where
  atTime A t _ := arrow A A (duration A t)
  append A s t _ _ := by
    change arrow A A _ = system.gluing.compose (arrow A A _) (arrow A A _)
    rw [compose, duration, duration, duration, mul_add, add_comm]
  reflect A s _ := adjoint A A _
  union A B t _ := by
    change arrow (A.sum B) (A.sum B) _ = system.union.tensor labels _ _
    rw [tensor]
    congr 1
    change (Nat.card (A.Index ⊕ B.Index) : ℝ) * t = _
    rw [Nat.card_sum, Nat.cast_add, add_mul]
    rfl
  cut {A B} f := by
    obtain ⟨s, rfl⟩ := (arrow A B).surjective f
    refine ⟨1, one_pos, arrow A B (s - duration B 1), ?_⟩
    exact (compose A B B _ _).trans (congrArg (arrow A B) (sub_add_cancel _ _))
  stable A _ _ := reflection.bar_outgoingClassEquiv system.hermitianLaws (A := A) (B := A) _

def parameter : system.Closed → ℝ := (arrow (o) (o)).symm

def ζ (x : system.Closed) : ℂ := Real.exp (-parameter x)

theorem ζ_arrow (s : ℝ) :
    ζ (arrow (o) (o) s) = (Real.exp (-s) : ℂ) := by
  simp [ζ, parameter]

theorem one_arrow : (1 : system.Closed) = arrow (o) (o) 0 := by
  change prepare labels (o) (outgoingClassEquiv weights (o) 0) = _
  rw [prepare, outgoingClassEquiv_natural]
  rfl

theorem ζ_nonconstant : ζ (arrow (o) (o) 1) ≠ ζ 1 := by
  rw [one_arrow, ζ_arrow, ζ_arrow, Ne, Complex.ofReal_inj, Real.exp_eq_exp]
  norm_num

/-- Closed bordisms have the ordinary topology in their real coordinate. -/
scoped instance topology : TopologicalSpace system.Closed :=
  TopologicalSpace.induced parameter inferInstance

theorem thermal : cylinders.Thermal := by
  intro A
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_induced_rng.mpr
  have h : Continuous (fun t : Set.Ioi (0 : ℝ) => duration A t) :=
    continuous_const.mul continuous_subtype_val
  apply h.congr
  intro t
  change duration A t = parameter (system.bordisms.bordismTrace (cylinders.cyl A t))
  rw [← cylinders.double_half A t t.property, cylinders.cyl_pos A _ (half_pos t.property)]
  have hketBordism (u : ℝ) : ketBordism labels A A (arrow A A u) = arrow (o) (A.sum (b A)) u := by
    unfold ketBordism arrow
    rw [outgoingClassEquiv_natural]
    rfl
  change _ = parameter (system.gluing.compose (dagger labels system.hermitianLaws system.regionConjugation
    (ketBordism labels A A (arrow A A _))) (ketBordism labels A A (arrow A A _)))
  rw [hketBordism, adjoint, compose]
  unfold parameter
  rw [Equiv.symm_apply_apply, duration, duration, ← mul_add, add_halves]

open scoped ComplexOrder

theorem scalar : system.ScalarAxioms ζ := by
  apply (system.scalarAxioms_iff).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    obtain ⟨s, rfl⟩ := (arrow (o) (o)).surjective x
    obtain ⟨t, rfl⟩ := (arrow (o) (o)).surjective y
    change ζ (system.gluing.compose _ _) = _
    rw [compose, ζ_arrow, ζ_arrow, ζ_arrow, neg_add, Real.exp_add,
      Complex.ofReal_mul, mul_comm]
  · rw [one_arrow, ζ_arrow, neg_zero, Real.exp_zero, Complex.ofReal_one]
  · intro A n f c
    -- Every preparation has one real amplitude, so the Gram form is an absolute square.
    let w (i : Fin n) := (arrow (o) A).symm (f i)
    let v (i : Fin n) := (Real.exp (-w i) : ℂ)
    have h (i j : Fin n) :
        ζ (system.asArrow.symm (system.gluing.compose
          (dagger labels system.hermitianLaws system.regionConjugation (f i)) (f j))) = star (v i) * v j := by
      have hfi (k : Fin n) : f k = arrow (o) A (w k) := ((arrow (o) A).apply_symm_apply _).symm
      rw [hfi i, hfi j, adjoint, compose]
      change ζ (arrow (o) (o) _) = _
      rw [ζ_arrow, neg_add, Real.exp_add, Complex.ofReal_mul, mul_comm]
      simp only [v, Complex.star_def, Complex.conj_ofReal]
    simp_rw [h]
    convert star_mul_self_nonneg (∑ i, c i * v i) using 1
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- This partition function and the cylinders satisfy the hypotheses, with θ ≠ 1. -/
theorem input : cylinders.Thermal ∧ system.Axioms ζ :=
  ⟨thermal, scalar, Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (Continuous.neg (show Continuous parameter from continuous_induced_dom)))⟩

end Wormholes.Consistency
