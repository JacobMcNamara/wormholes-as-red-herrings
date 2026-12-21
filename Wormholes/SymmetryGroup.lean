module

public import Wormholes.ClosedSymmetry

/-!
# The group of symmetries and a criterion for compactness

Consider families of surjective linear isometries of complete
complex normed spaces. On Hilbert spaces these are unitaries.
We take the full group preserving a specified unit vector,
intertwining the specified operators and respecting the specified
tensor products of vectors. Its topology is pointwise norm
convergence of the operators and their inverses.

For compactness it suffices that, on each space, the group
intertwine a family of compact endomorphisms whose ranges have
dense union. In the QFT application we use Ĉ_B(β) for β > 0.
The density follows from (4.8).
-/

@[expose] public section

open Set Filter
open scoped Topology

universe uB uE uA uT

namespace Wormholes

/-- A vector, a family of bounded operators and tensor maps. We form the
group of families of surjective linear isometries preserving these data. -/
structure SymmetrySystem (B : Type uB) (E : B → Type uE)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)] where
  unitObject : B
  unitVector : E unitObject
  OperatorIndex : B → B → Type uA
  op : ∀ {a b}, OperatorIndex a b → E a →L[ℂ] E b
  Tensor : Type uT
  left : Tensor → B
  right : Tensor → B
  output : Tensor → B
  tensor : ∀ t, E (left t) × E (right t) → E (output t)
  continuous_tensor : ∀ t, Continuous (tensor t)

/-- A pointwise-continuous family of linear isometries acts jointly
continuously. Uniform preservation of distance controls the moving vector. -/
theorem continuous_joint_isometryEvaluation
    {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : X → H →ₗᵢ[ℂ] H)
    (hpointwise : ∀ x, Continuous (fun g => F g x)) :
    Continuous (fun p : X × H => F p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have h₁ := Metric.tendsto_nhds.mp
    (continuous_snd.continuousAt : ContinuousAt (fun q : X × H => q.2) p)
    (ε / 2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp
    (((hpointwise p.2).comp continuous_fst).continuousAt :
      ContinuousAt (fun q : X × H => F q.1 p.2) p)
    (ε / 2) (half_pos hε)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  change dist (F q.1 p.2) (F p.1 p.2) < ε / 2 at hq₂
  calc
    dist (F q.1 q.2) (F p.1 p.2) ≤
        dist (F q.1 q.2) (F q.1 p.2) + dist (F q.1 p.2) (F p.1 p.2) := dist_triangle _ _ _
    _ = dist q.2 p.2 + dist (F q.1 p.2) (F p.1 p.2) := by rw [(F q.1).dist_map]
    _ < ε := by linarith

namespace SymmetrySystem

variable {B : Type uB} {E : B → Type uE}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  (D : SymmetrySystem.{uB,uE,uA,uT} B E)

/-- Preservation of the unit vector, every specified arrow, and every tensor map. -/
def Compatible (U : ∀ b, E b ≃ₗᵢ[ℂ] E b) : Prop :=
  U D.unitObject D.unitVector = D.unitVector ∧
  (∀ a b (T : D.OperatorIndex a b) x, U b (D.op T x) = D.op T (U a x)) ∧
  (∀ t x y, U (D.output t) (D.tensor t (x, y)) =
    D.tensor t (U (D.left t) x, U (D.right t) y))

/-- The subgroup includes every compatible family of unitary operators. -/
def unitarySubgroup : Subgroup (∀ b, E b ≃ₗᵢ[ℂ] E b) where
  carrier := {U | D.Compatible U}
  one_mem' := by
    exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    intro U V hU hV
    refine ⟨?_, ?_, ?_⟩
    · change U D.unitObject (V D.unitObject D.unitVector) = D.unitVector
      rw [hV.1, hU.1]
    · intro a b T x
      change U b (V b (D.op T x)) = D.op T (U a (V a x))
      rw [hV.2.1 a b T, hU.2.1 a b T]
    · intro t x y
      change U (D.output t) (V (D.output t) (D.tensor t (x, y))) =
        D.tensor t (U (D.left t) (V (D.left t) x), U (D.right t) (V (D.right t) y))
      rw [hV.2.2 t, hU.2.2 t]
  inv_mem' := by
    intro U hU
    refine ⟨?_, ?_, ?_⟩
    · change (U D.unitObject).symm D.unitVector = D.unitVector
      apply (U D.unitObject).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hU.1]
    · intro a b T x
      change (U b).symm (D.op T x) = D.op T ((U a).symm x)
      apply (U b).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hU.2.1 a b T,
        LinearIsometryEquiv.apply_symm_apply]
    · intro t x y
      change (U (D.output t)).symm (D.tensor t (x, y)) =
        D.tensor t ((U (D.left t)).symm x, (U (D.right t)).symm y)
      apply (U (D.output t)).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hU.2.2 t,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The full symmetry group, as a distinct type so that its strong pointwise
topology does not inherit an operator-norm topology. -/
def Aut := D.unitarySubgroup

instance : Group D.Aut := inferInstanceAs (Group D.unitarySubgroup)

/-- The unitary operator on a slice associated to a symmetry. -/
def operator (g : D.Aut) (b : B) : E b ≃ₗᵢ[ℂ] E b := g.val b

/-- The group representation on each supplied state space. -/
def operatorHom (b : B) : D.Aut →* (E b ≃ₗᵢ[ℂ] E b) where
  toFun := fun g => D.operator g b
  map_one' := rfl
  map_mul' _ _ := rfl

theorem operator_compatible (g : D.Aut) : D.Compatible (D.operator g) := g.property

/-- Paired pointwise coordinates for a symmetry and its inverse. -/
def coordinates : D.Aut → SymmetryCoordinates E := unitaryAndInverseValues D.operator

theorem coordinates_injective : Function.Injective D.coordinates := by
  intro g h hgh
  apply Subtype.ext
  funext b
  ext x
  exact congrArg (fun f : SymmetryCoordinates E => f (false, ⟨b, x⟩)) hgh

instance : TopologicalSpace D.Aut := TopologicalSpace.induced D.coordinates inferInstance

theorem coordinates_isEmbedding : Topology.IsEmbedding D.coordinates :=
  ⟨⟨rfl⟩, D.coordinates_injective⟩

theorem continuous_coordinates : Continuous D.coordinates := continuous_induced_dom

instance : T2Space D.Aut := D.coordinates_isEmbedding.t2Space

theorem continuous_operator_apply (b : B) (x : E b) :
    Continuous (fun g : D.Aut => D.operator g b x) := by
  have h : Continuous (fun f : SymmetryCoordinates E => f (false, ⟨b, x⟩)) :=
    continuous_apply _
  exact h.comp D.continuous_coordinates

theorem continuous_operator_symm_apply (b : B) (x : E b) :
    Continuous (fun g : D.Aut => (D.operator g b).symm x) := by
  have h : Continuous (fun f : SymmetryCoordinates E => f (true, ⟨b, x⟩)) :=
    continuous_apply _
  exact h.comp D.continuous_coordinates

/-- The action of the full symmetry group on each state space is jointly
continuous in the strong topology. -/
theorem continuous_action (b : B) :
    Continuous (fun p : D.Aut × E b => D.operator p.1 b p.2) :=
  continuous_joint_isometryEvaluation
    (fun g : D.Aut => (D.operator g b).toLinearIsometry) (D.continuous_operator_apply b)

theorem continuous_inverse : Continuous (fun g : D.Aut => g⁻¹) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨tag, b, x⟩
  cases tag with
  | false => exact D.continuous_operator_symm_apply b x
  | true => exact D.continuous_operator_apply b x

theorem continuous_multiply : Continuous (fun p : D.Aut × D.Aut => p.1 * p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨tag, b, x⟩
  cases tag with
  | false =>
    exact (continuous_joint_isometryEvaluation
      (fun g : D.Aut => (D.operator g b).toLinearIsometry)
      (D.continuous_operator_apply b)).comp
      (continuous_fst.prodMk ((D.continuous_operator_apply b x).comp continuous_snd))
  | true =>
    exact (continuous_joint_isometryEvaluation
      (fun g : D.Aut => (D.operator g b).symm.toLinearIsometry)
      (D.continuous_operator_symm_apply b)).comp
      (continuous_snd.prodMk ((D.continuous_operator_symm_apply b x).comp continuous_fst))

instance : IsTopologicalGroup D.Aut where
  continuous_mul := D.continuous_multiply
  continuous_inv := D.continuous_inverse

/-- Compatibility conditions expressed on unrestricted paired coordinates. -/
def coordinateCompatible (f : SymmetryCoordinates E) : Prop :=
  f (false, ⟨D.unitObject, D.unitVector⟩) = D.unitVector ∧
  (∀ a b (T : D.OperatorIndex a b) x,
    f (false, ⟨b, D.op T x⟩) = D.op T (f (false, ⟨a, x⟩))) ∧
  (∀ t x y, f (false, ⟨D.output t, D.tensor t (x, y)⟩) =
    D.tensor t (f (false, ⟨D.left t, x⟩), f (false, ⟨D.right t, y⟩)))

theorem isClosed_coordinateCompatible :
    IsClosed {f : SymmetryCoordinates E | D.coordinateCompatible f} := by
  simp only [coordinateCompatible, Set.ofPred_and]
  refine (isClosed_symmetry_unit_constraint D.unitObject D.unitVector).inter
    (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun T =>
      isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (by fun_prop) (by
        exact (D.continuous_tensor t).comp
          ((continuous_apply _).prodMk (continuous_apply _)))

theorem coordinates_sound (g : D.Aut) : D.coordinateCompatible (D.coordinates g) :=
  D.operator_compatible g

/-- Every admissible unitary coordinate family comes from an element of the
group. Thus no separate maximality axiom is required for this construction. -/
theorem coordinates_full (f : SymmetryCoordinates E)
    (hunitary : IsUnitaryCoordinateFamily f) (hcompatible : D.coordinateCompatible f) :
    ∃ g : D.Aut, D.coordinates g = f := by
  obtain ⟨V, hV⟩ := exists_unitaryFamily_of_coordinates hunitary
  have hcompat : D.Compatible V := by
    rw [← hV] at hcompatible
    exact hcompatible
  exact ⟨⟨V, hcompat⟩, hV⟩

theorem isClosed_coordinates_range : IsClosed (Set.range D.coordinates) :=
  isClosed_unitaryFamily_range D.operator D.coordinateCompatible
    D.isClosed_coordinateCompatible D.coordinates_sound D.coordinates_full

/-- The full symmetry group is compact when the specified arrows include
compact operators whose joint ranges approximate each state. -/
theorem compactSpace_of_compact_arrows
    [∀ b, CompleteSpace (E b)] {J : B → Type*}
    (cylinder : ∀ b, J b → D.OperatorIndex b b)
    (hcompact : ∀ b j, IsCompactOperator (D.op (cylinder b j)))
    (happrox : ∀ b (x : E b), ∀ ε > 0,
      ∃ j y, dist (D.op (cylinder b j) y) x < ε) : CompactSpace D.Aut := by
  apply compactSpace_of_isEmbedding_symmetryCoordinates D.operator D.coordinates_isEmbedding
  apply isCompact_closedSymmetry_range D.operator
    (fun b j => D.op (cylinder b j)) hcompact
    (fun b j g x => (D.operator_compatible g).2.1 b b (cylinder b j) x)
    happrox D.coordinateCompatible D.isClosed_coordinateCompatible
    D.coordinates_sound D.coordinates_full

/-- The symmetry group is compact if on each space a family of compact
operators among the given ones converges strongly to the identity.
In the QFT application these are the Ĉ_B(β) of (4.8). -/
theorem compactSpace_of_strong_compact_arrows
    [∀ b, CompleteSpace (E b)] {J : B → Type*}
    (cylinder : ∀ b, J b → D.OperatorIndex b b)
    (l : ∀ b, Filter (J b)) [∀ b, (l b).NeBot]
    (hcompact : ∀ b j, IsCompactOperator (D.op (cylinder b j)))
    (hstrong : ∀ b (x : E b),
      Tendsto (fun j => D.op (cylinder b j) x) (l b) (𝓝 x)) : CompactSpace D.Aut := by
  apply D.compactSpace_of_compact_arrows cylinder hcompact
  intro b x ε hε
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp (hstrong b x) ε hε).exists
  exact ⟨j, x, hj⟩

end SymmetrySystem
end Wormholes
