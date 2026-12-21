module

public import Wormholes.SourceUnitaryStructure
public import Wormholes.SourceAmplitude
public import Wormholes.BordismAxioms

/-!
# The partition function on closed 𝓧-bordisms

Axioms 4.1–4.4 define a continuous function on 𝓧-isomorphism
classes. The quotient topology is final for all maps x ↦ [(M,x)]
with M fixed. `closedHomeomorph` identifies this moduli space
with the closed bordisms, and `zetaOnClasses_apply` checks that the
value on a representative is ζ(M,x). We keep Axiom 4.5 on
Euclidean preparations with any given boundary B.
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


open GeometricAmplitude
open scoped Topology

/-- Final topology for the maps 𝓧(M) → {closed 𝓧-manifolds up to 𝓧-isomorphism}. -/
@[instance_reducible] def XStructureTopology.classes (structureTopology : sources.XStructureTopology) : TopologicalSpace sources.ClosedIsoClass :=
  letI := structureTopology.onStructures
  finalTopology sources.classOf

namespace Kinematic

variable {conjugation : sources.Conjugation} {structureTopology : sources.XStructureTopology} {ζ : ∀ m,
  sources.XStructureOnClosed m → ℂ}
  (hζ : Kinematic conjugation structureTopology ζ)

/-- The unique function on the original quotient, preserving disjoint union. -/
def value : sources.ClosedIsoClass →* ℂ := ((kinematic_iff conjugation structureTopology ζ).mp hζ).exists.choose

theorem value_spec :
    Continuous[structureTopology.classes,inferInstance] hζ.value ∧
      (∀ c, hζ.value (conjugation.onClasses c) = star (hζ.value c)) ∧
      ∀ m x, hζ.value (sources.classOf m x) = ζ m x :=
  ((kinematic_iff conjugation structureTopology ζ).mp hζ).exists.choose_spec

end Kinematic

namespace UnitaryStructure

variable (unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel)

/-- Axioms 4.1–4.5 for 𝓧 presented by groupoids. The reflection
pairing uses the germs at B and the Hermitian structure ρ_B. -/
structure Axioms (structureTopology : sources.XStructureTopology) (ζ : ∀ m, sources.XStructureOnClosed m →
    ℂ) : Prop
    extends Kinematic unitaryStructure.conjugation structureTopology ζ where
  positive : Filling.ReflectionPositive.{u,v,h,v',u',_,_,w} unitaryStructure.conjugation
    unitaryStructure.reflection ζ

variable [LocallyCompactSpace ModelSpace]

@[instance_reducible] def closedTopology (structureTopology : sources.XStructureTopology) :
    TopologicalSpace unitaryStructure.category.Closed :=
  TopologicalSpace.induced unitaryStructure.closed structureTopology.classes

def closedHomeomorph (structureTopology : sources.XStructureTopology) :
    letI := structureTopology.classes
    letI := unitaryStructure.closedTopology structureTopology
    unitaryStructure.category.Closed ≃ₜ sources.ClosedIsoClass := by
  letI := structureTopology.classes
  letI := unitaryStructure.closedTopology structureTopology
  refine ⟨unitaryStructure.closed.toEquiv,continuous_induced_dom,continuous_induced_rng.mpr ?_⟩
  change Continuous (fun x => unitaryStructure.closed (unitaryStructure.closed.symm x))
  simp only [MulEquiv.apply_symm_apply]
  exact continuous_id

variable {unitaryStructure} {structureTopology : sources.XStructureTopology} {ζ : ∀ m,
  sources.XStructureOnClosed m → ℂ}

namespace Axioms

variable (hζ : unitaryStructure.Axioms structureTopology ζ)

/-- Evaluate ζ on the 𝓧-isomorphism class of a closed bordism. -/
def zetaOnClasses : unitaryStructure.category.Closed → ℂ := hζ.toKinematic.value ∘ unitaryStructure.closed

theorem zetaOnClasses_apply (n : sources.ClosedXManifold) :
    hζ.zetaOnClasses (ofPresentation unitaryStructure.reverses n) = ζ n.1 n.2 := by
  unfold zetaOnClasses
  erw [Function.comp_apply,unitaryStructure.closed_presentation]
  exact hζ.toKinematic.value_spec.2.2 n.1 n.2

theorem continuous_zetaOnClasses : Continuous[unitaryStructure.closedTopology structureTopology,inferInstance]
    hζ.zetaOnClasses := by
  let _ := structureTopology.classes
  let _ := unitaryStructure.closedTopology structureTopology
  exact hζ.toKinematic.value_spec.1.comp (unitaryStructure.closedHomeomorph structureTopology).continuous

end Axioms
end UnitaryStructure
end Wormholes.Source.SmoothStack
