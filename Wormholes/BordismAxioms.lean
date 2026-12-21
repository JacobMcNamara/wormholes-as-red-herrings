module

public import Wormholes.UnitaryBordism

/-!
# The scalar input in Axioms 4.1–4.5

Use the actual closed bordisms and arbitrary finite lists of preparations.
The inequality is in the positive cone of ℂ, so the imaginary part vanishes.
Lists may have repetitions. We give both directions of the comparison
with the finitely supported formulation. Two-point positivity on closed
classes already implies reality. Requiring only a nonnegative real part
in the positivity test would invalidate this argument.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component

open scoped ComplexOrder

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

/-- These are the algebraic conditions, prior to specifying a topology. -/
structure ScalarAxioms (ζ : unitaryBordisms.Closed → ℂ) : Prop where
  /-- Redundant for complex-cone positivity. See `scalarAxioms_iff`. -/
  reality : ∀ M, ζ (star M) = star (ζ M)
  multiplicative : ∀ M N, ζ (M * N) = ζ M * ζ N
  normalized : ζ 1 = 1
  /-- Reflection positivity on every boundary, including disconnected ones. -/
  positive : ∀ A (n : ℕ) (f : Fin n → BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) A)
    (c : Fin n → ℂ),
    0 ≤ ∑ i, ∑ j, star (c i) * c j *
      ζ (unitaryBordisms.asArrow.symm (unitaryBordisms.gluing.compose (dagger hermitianData
        unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation (f i)) (f j)))

/-- Axioms 4.1–4.5 with the chosen topology on closed bordisms. -/
structure Axioms [TopologicalSpace unitaryBordisms.Closed] (ζ : unitaryBordisms.Closed → ℂ)
    : Prop extends unitaryBordisms.ScalarAxioms ζ where
  /-- Continuity on the specified space of closed bordisms (Axiom 4.4). -/
  continuous : Continuous ζ

end UnitaryBordism

/-- Two-point reflection positivity forces Hermitian symmetry even
without a separate assumption on the diagonal. -/
theorem hermitian_of_two_point {I : Type*} (g : I → I → ℂ)
    (h : ∀ (f : Fin 2 → I) (c : Fin 2 → ℂ),
      0 ≤ ∑ i, ∑ j, star (c i) * c j * g (f i) (f j))
    (x y : I) : g y x = star (g x y) := by
  have t (a : ℂ) := (Complex.nonneg_iff.mp (h ![x, y] ![1, a])).2
  have hp := t 1
  have hn := t (-1)
  have hi := t Complex.I
  have hj := t (-Complex.I)
  simp [Fin.sum_univ_two, Complex.mul_im] at hp hn hi hj
  apply Complex.ext <;> simp <;> linarith

theorem PositiveKernel.finite_nonneg {I : Type*} (K : PositiveKernel I)
    (n : ℕ) (f : Fin n → I) (c : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * K.value (f i) (f j) := by
  let x := ∑ i, c i • K.ket (f i)
  have h : 0 ≤ inner ℂ x x := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg ‖x‖, rfl⟩
  unfold x at h
  rw [sum_inner] at h
  simp only [inner_sum, inner_smul_left, inner_smul_right, K.inner_ket, ← mul_assoc] at h
  simpa only [starRingEnd_apply, mul_comm, mul_left_comm, mul_assoc] using h

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData) {ζ : unitaryBordisms.Closed → ℂ}

/-- The assumption here uses only two closed bordisms at a time. -/
theorem reality_of_positive
    (p : ∀ (f : Fin 2 → BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary))
      (c : Fin 2 → ℂ),
      0 ≤ ∑ i, ∑ j, star (c i) * c j *
        ζ (unitaryBordisms.asArrow.symm (unitaryBordisms.gluing.compose (dagger hermitianData
          unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation (f i)) (f j))))
    (M : unitaryBordisms.Closed) : ζ (star M) = star (ζ M) := by
  have h := hermitian_of_two_point (fun x y : unitaryBordisms.Closed => ζ (star x * y)) p 1 M
  have e : star (1 : unitaryBordisms.Closed) = 1 := unitaryBordisms.bordisms.dag_empty
  rwa [e, one_mul, mul_one] at h

theorem scalarAxioms_iff :
    unitaryBordisms.ScalarAxioms ζ ↔ (∀ M N, ζ (M * N) = ζ M * ζ N) ∧ ζ 1 = 1 ∧
      ∀ A (n : ℕ) (f : Fin n → BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) A) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, star (c i) * c j *
          ζ (unitaryBordisms.asArrow.symm (unitaryBordisms.gluing.compose (dagger hermitianData
            unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation (f i)) (f j))) := by
  refine ⟨fun h => ⟨h.multiplicative, h.normalized, h.positive⟩, ?_⟩
  rintro ⟨m, e, p⟩
  exact ⟨unitaryBordisms.reality_of_positive (p (emptyBoundary) 2), m, e, p⟩

variable {unitaryBordisms}

/-- A test for the precise topological hypothesis needed for reconstruction.
A compatible topology need not be Hausdorff. The implication from any
given topology uses just composition of continuous maps. -/
theorem compatible_topology_iff (cylinders : unitaryBordisms.Cylinders) :
    (∃ τ : TopologicalSpace unitaryBordisms.Closed, letI := τ
      unitaryBordisms.Axioms ζ ∧ cylinders.Thermal) ↔
    unitaryBordisms.ScalarAxioms ζ ∧ ∀ A,
      ContinuousOn (fun t => ζ (unitaryBordisms.bordisms.bordismTrace (cylinders.cyl A t))) (Set.Ioi (0 :
        ℝ)) := by
  constructor
  · rintro ⟨τ,hζ,ht⟩
    exact ⟨hζ.toScalarAxioms, fun A => hζ.continuous.comp_continuousOn (ht A)⟩
  · rintro ⟨hζ,ht⟩
    let _ := TopologicalSpace.induced ζ inferInstance
    refine ⟨inferInstance, ⟨hζ, continuous_induced_dom⟩, fun A => ?_⟩
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp (ht A)))

section Topology
variable [TopologicalSpace unitaryBordisms.Closed]

def Axioms.partition (h : unitaryBordisms.Axioms ζ) : PartitionFunction unitaryBordisms.bordisms.reflection where
  ζ := {
    toFun := ζ
    map_one' := h.normalized
    map_mul' := h.multiplicative
    map_star' := h.reality }
  continuous_ζ := h.continuous
  reflectionPositive A := GeometricAmplitude.finsupp_nonneg_of_fin
    (fun x y => ζ (unitaryBordisms.bordisms.reflection.overlap (B := A) x y))
    (fun n f c => (Complex.nonneg_iff.mp (h.positive A n f c)).1)

theorem axioms (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection) :
    unitaryBordisms.Axioms partitionFunction.ζ where
  reality := map_star partitionFunction.ζ
  multiplicative := map_mul partitionFunction.ζ
  normalized := map_one partitionFunction.ζ
  continuous := partitionFunction.continuous_ζ
  positive A n f c := (partitionFunction.kernel A).finite_nonneg n f c

theorem axioms_iff : unitaryBordisms.Axioms ζ ↔
    ∃ partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection, ⇑partitionFunction.ζ = ζ := by
  refine ⟨fun h => ⟨h.partition,rfl⟩, ?_⟩
  rintro ⟨partitionFunction,rfl⟩
  exact axioms partitionFunction

end Topology

/-- The positive kernel uses only the values on closed bordisms. A discrete
topology on closed bordisms allows reuse of the partition function interface. -/
def ScalarAxioms.kernel (h : unitaryBordisms.ScalarAxioms ζ) (A : Boundary.{w} Component) :
    PositiveKernel (unitaryBordisms.bordisms.reflection.Filling A) :=
  let _ : TopologicalSpace unitaryBordisms.Closed := ⊥
  let hz : unitaryBordisms.Axioms ζ := ⟨h, continuous_bot⟩
  hz.partition.kernel A

@[simp]
theorem ScalarAxioms.kernel_value (h : unitaryBordisms.ScalarAxioms ζ) (A : Boundary.{w} Component)
    (x y : unitaryBordisms.bordisms.reflection.Filling A) :
    (h.kernel A).value x y = ζ (unitaryBordisms.bordisms.reflection.overlap x y) := rfl

end UnitaryBordism
end Wormholes
