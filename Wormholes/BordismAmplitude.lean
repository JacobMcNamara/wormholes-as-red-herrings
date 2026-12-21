module

public import Wormholes.BordismReconstruction
public import Wormholes.FunctorialQFTEquiv

/-!
# Reconstruction from bordisms and their boundary identifications
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r i a h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

namespace Bordisms
open TracePairingData
variable {bordisms : Bordisms.{u,v,r} Closed Obj}

open GeometricAmplitude

variable {M : Type*} {X : M → Type*} [∀ m, TopologicalSpace (X m)]
  (classOf : ∀ m, X m → Closed) (cylinders : bordisms.Cylinders) (conjugation : Conjugation cylinders)

/-- Axioms 4.1–4.5 on representatives, assuming isomorphism invariance,
the indicated bordism identities and a continuous family of representatives
of the closed manifolds tr_Bord C_A(β) for each A and β > 0.
The QFT constructed in (a) has partition function ζ(m,x) for every
𝓧-structure x on m. The spatial manifolds may be disconnected. -/
theorem reconstruction (ζ : ∀ m, X m → ℂ)
    (onto : Function.Surjective (evaluation classOf))
    (invariant : ConstantOnClasses classOf ζ) (axioms : AxiomsOnRepresentatives classOf bordisms.reflection ζ)
    (manifold : Obj → M) (xStructure : ∀ A, ℝ → X (manifold A))
    (continuous : ∀ A, ContinuousOn (xStructure A) (Set.Ioi (0 : ℝ)))
    (trace_eq : ∀ A t (ht : 0 < t),
      classOf (manifold A) (xStructure A t) = bordisms.bordismTrace (cylinders.atTime A t ht)) :
    letI := finalTopology classOf
    let ht := cylinders.thermal_of_representatives classOf manifold xStructure continuous trace_eq
    ∀ {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)} {boundaryGeometry :
      boundaryOps.BoundaryGeometry.{a}}, Diagrams boundaryGeometry →
      ∃ partitionFunction : PartitionFunction bordisms.reflection,
        (∀ m x, partitionFunction.ζ (classOf m x) = ζ m x) ∧
        (∃ 𝒵 : FunctorialQFT.{max v r} boundaryOps partitionFunction, ∀ m x,
          𝒵.evolution.emptyUnitary (𝒵.evolution.op (bordisms.closed.symm (classOf m x)) 𝒵.evolution.one) =
            ζ m x) ∧
        (∀ (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (𝒵' : FunctorialQFT.{h'} boundaryOps
          partitionFunction), Nonempty (𝒵.Iso 𝒵')) ∧
        (∀ 𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction,
          CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧
            ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
              𝒵.evolution.op f 𝒵.evolution.one))).topologicalClosure = fixedSubspace (𝒵.action A)) := by
  let _ := finalTopology classOf
  intro ht boundaryOps boundaryGeometry Y
  let partitionFunction := partitionFunction classOf bordisms.reflection ζ onto invariant axioms
  have hZ := partitionFunction_apply classOf bordisms.reflection ζ onto invariant axioms
  obtain ⟨𝒵⟩ := Y.existence partitionFunction
  exact ⟨partitionFunction, hZ, ⟨𝒵, fun m x => (Diagrams.closed_value 𝒵 _).trans (hZ m x)⟩,
    Y.uniqueness, Y.invariance⟩

end Bordisms
end Wormholes
