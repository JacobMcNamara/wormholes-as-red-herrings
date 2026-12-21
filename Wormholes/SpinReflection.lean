module

public import Wormholes.FunctorialQFT
public import Wormholes.SpinReflectionLift
public import Wormholes.SpinReflectionLine

/-!
# A local obstruction to a strictly involutive natural antiunitary

Naturality for a single reflected family of positive cylinders suffices.
The assumption on the state space is a one-dimensional representation on
which the spin deck transformation acts as minus the identity. No choice
of a canonical antiunitary or formula for the ket of a cylinder is used.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.BoundaryOps.SpinReflection

universe i h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets} {A : Obj}
    {partitionFunction : PartitionFunction reflection}
  (spinReflection : boundaryOps.SpinReflection A) (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    (κ : boundaryOps.Iso A (kets.bar (kets.bar A)))

/-- Naturality on all positive collars of the reflection descends to
the unthickened boundary isomorphism by strong convergence. -/
theorem reflection_natural
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ t : ℝ, 0 < t → ∀ x,
      𝒵.evolution.op (boundaryOps.post (boundaryOps.comp κ spinReflection.conjugateReflection)
        (cylinders.cyl (kets.bar A) t)) (T x) =
        V (𝒵.evolution.op (boundaryOps.post spinReflection.reflection (cylinders.cyl A t)) x))
    (x : 𝒵.evolution.stateSpace A) : 𝒵.map (boundaryOps.comp κ spinReflection.conjugateReflection)
      (T x) = V (𝒵.map spinReflection.reflection x) := by
  apply tendsto_nhds_unique
    ((𝒵.map (boundaryOps.comp κ spinReflection.conjugateReflection)).continuous.continuousAt.tendsto.comp
      (𝒵.evolution.nondegenerate (kets.bar A) (T x)))
  apply (V.continuous.continuousAt.tendsto.comp
    ((𝒵.map spinReflection.reflection).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A
      x))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [𝒵.post, Function.comp_apply] using (hn t ht x).symm

/-- The obstruction uses only two antiunitaries and naturality for
the reflected cylinders. Here `κ` denotes the specified ordinary double
identification. -/
theorem no_involutive_pair (frameLift : spinReflection.FrameLift)
    (dim : Module.finrank ℂ (𝒵.evolution.stateSpace A) = 1)
    (odd : ∀ x, 𝒵.map (boundaryOps.twist A) x = -x)
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ t : ℝ, 0 < t → ∀ x,
      𝒵.evolution.op (boundaryOps.post (boundaryOps.comp κ spinReflection.conjugateReflection)
        (cylinders.cyl (kets.bar A) t)) (T x) =
        V (𝒵.evolution.op (boundaryOps.post spinReflection.reflection (cylinders.cyl A t)) x))
    (hi : ∀ x, V (T x) = 𝒵.map κ x) : False := by
  refine no_involutive_reflection_on_line dim (𝒵.map spinReflection.reflection)
    (𝒵.map (boundaryOps.comp κ spinReflection.conjugateReflection))
    (𝒵.map κ) T V (spinReflection.reflection_natural 𝒵 κ T V hn) hi ?_
  intro x
  rw [𝒵.comp, ← 𝒵.comp spinReflection.conjugateReflection spinReflection.reflection,
    spinReflection.square frameLift, odd, map_neg]

/-- A natural family on all bordisms cannot square to the specified
ordinary identification on this line if conjugation sends the reflected
cylinders to the cylinders of the conjugate reflection. -/
theorem no_involutiveAntiunitary (frameLift : spinReflection.FrameLift)
    (dim : Module.finrank ℂ (𝒵.evolution.stateSpace A) = 1)
    (odd : ∀ x, 𝒵.map (boundaryOps.twist A) x = -x)
    (conj : ∀ {X Y}, bordisms.Hom X Y → bordisms.Hom (kets.bar X) (kets.bar Y))
    (hcyl : ∀ t : ℝ, 0 < t → conj (boundaryOps.post spinReflection.reflection (cylinders.cyl A t)) =
      boundaryOps.post (boundaryOps.comp κ spinReflection.conjugateReflection) (cylinders.cyl (kets.bar A) t))
    (T : ∀ X, 𝒵.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar X))
    (hn : ∀ {X Y} (f : bordisms.Hom X Y) (x : 𝒵.evolution.stateSpace X),
      𝒵.evolution.op (conj f) (T X x) = T Y (𝒵.evolution.op f x))
    (hi : ∀ x, T (kets.bar A) (T A x) = 𝒵.map κ x) : False := by
  refine spinReflection.no_involutive_pair 𝒵 κ frameLift dim odd (T A) (T (kets.bar A)) ?_ hi
  intro t ht x
  rw [← hcyl t ht, hn]

end Wormholes.TracePairingData.BoundaryOps.SpinReflection
