module

public import Wormholes.SourceZeta

/-!
# From reflection positivity to a partition function on bordisms

Every M : ∅ ⟶ B is represented by a compact region with outgoing
boundary B, and every overlap is represented by a closed 𝓧-manifold.
Choose representatives, apply (4.4) and use 𝓧-isomorphism invariance.
This works for disconnected B and lists with repetitions.

`partition` passes from finite lists to finitely supported coefficients
on bordisms. In `categorical` the associated Hermitian kernel
recovers the full complex inequality. The result is independent of
the choices by `zetaOnClasses_unique`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


namespace UnitaryStructure

variable [LocallyCompactSpace ModelSpace] {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources
  boundaryModel}
  {structureTopology : sources.XStructureTopology} {ζ : ∀ m, sources.XStructureOnClosed m → ℂ}
local notation "bordismCategory" => unitaryStructure.category
local notation "reflection" => unitaryStructure.category.bordisms.reflection

namespace Axioms

variable (hζ : unitaryStructure.Axioms structureTopology ζ)

theorem zetaOnClasses_pairing (B : unitaryStructure.Boundaries) (n : ℕ)
    (f : Fin n → unitaryStructure.Bordism unitaryStructure.empty B) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j *
      hζ.zetaOnClasses ((reflection).overlap (B := B) (f i) (f j))).re := by
  let q := family (boundaryComponents unitaryStructure.forgetHermitian B)
  choose x hx using fun i => Filling.exists_rep unitaryStructure.reverses (f i)
  choose m hm using fun i j =>
    sources.exists_presentation (unitaryStructure.closed ((reflection).overlap (B := B) (f i) (f j)))
  have hp := hζ.positive B q n x (fun i j => (m i j).1) (fun i j => (m i j).2)
    (fun i j => (unitaryStructure.pairing q (hx i) (hx j) _).mpr (hm i j)) c
  have e (i j) : hζ.zetaOnClasses ((reflection).overlap (B := B) (f i) (f j)) = ζ (m i j).1 (m i j).2 := by
    change hζ.toKinematic.value _ = _
    rw [← hm]
    exact hζ.toKinematic.value_spec.2.2 _ _
  simp only [e]
  exact hp

def partition :
    letI := unitaryStructure.closedTopology structureTopology
    PartitionFunction (reflection) := by
  letI := unitaryStructure.closedTopology structureTopology
  refine {
    ζ := {
      toFun := hζ.zetaOnClasses
      map_one' := ?_
      map_mul' := ?_
      map_star' := ?_ }
    continuous_ζ := hζ.continuous_zetaOnClasses
    reflectionPositive := fun B => GeometricAmplitude.finsupp_nonneg_of_fin
      (fun x y => hζ.zetaOnClasses ((reflection).overlap (B := B) x y)) (hζ.zetaOnClasses_pairing B) }
  · change hζ.toKinematic.value (unitaryStructure.closed 1) = 1
    rw [map_one,map_one]
  · intro a b
    change hζ.toKinematic.value (unitaryStructure.closed (a * b)) = _
    rw [map_mul,map_mul]
    rfl
  · intro a
    change hζ.toKinematic.value (unitaryStructure.closed (star a)) = _
    rw [unitaryStructure.closed_star]
    exact hζ.toKinematic.value_spec.2.1 _

/-- The actual scalar hypotheses of categorical reconstruction. -/
theorem categorical :
    letI := unitaryStructure.closedTopology structureTopology
    (bordismCategory).Axioms hζ.zetaOnClasses := by
  let _ := unitaryStructure.closedTopology structureTopology
  exact UnitaryBordism.axioms hζ.partition

theorem zetaOnClasses_unique (Z : (bordismCategory).Closed → ℂ)
    (h : ∀ m : sources.ClosedXManifold, Z (ofPresentation unitaryStructure.reverses m) = ζ m.1 m.2) :
    Z = hζ.zetaOnClasses := by
  funext x
  obtain ⟨m,e⟩ := sources.exists_presentation (unitaryStructure.closed x)
  have he : (ofPresentation unitaryStructure.reverses m : (bordismCategory).Closed) = x :=
    unitaryStructure.closed.injective ((unitaryStructure.closed_presentation m).trans e)
  rw [← he,h,hζ.zetaOnClasses_apply]

end Axioms
end UnitaryStructure
end Wormholes.Source.SmoothStack
