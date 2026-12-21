module

public import Wormholes.GeometricAmplitude
public import Wormholes.UnitaryReconstruction

/-!
# Reconstruction from amplitudes on source spaces
-/

@[expose] public noncomputable section

namespace Wormholes.GeometricAmplitude
open TracePairingData

universe u v w r h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {M : Type*} {X : M → Type*} [∀ m, TopologicalSpace (X m)]
  (classOf : ∀ m, X m → Closed)
  {reflection : ReflectionData.{u,v,w} Closed Obj} {bordisms : TracePairingData.{u,v,w,r} reflection}

/-- Reconstruction using the values before taking isomorphism classes.
The source space topology on each fixed manifold is arbitrary. The
geometric gluing system and its coherence laws are explicit inputs. -/
theorem reconstruct (ζ : ∀ m, X m → ℂ)
    (onto : Function.Surjective (evaluation classOf))
    (invariant : ConstantOnClasses classOf ζ) (axioms : AxiomsOnRepresentatives classOf reflection ζ) :
    letI := finalTopology classOf
    ∀ {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
      bordisms.CylinderSemigroup}
      {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
        boundaryOps.SymmetricLaws),
      boundaryOps.UnitorLaws → boundaryOps.TwistLaws → boundaryOps.Triangles →
      (∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
        (disjointUnion.obj A B)) →
      (∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) → boundaryOps.Pentagon →
        boundaryOps.Hexagon →
      ∃ partitionFunction : PartitionFunction reflection,
        (∀ m x, partitionFunction.ζ (classOf m x) = ζ m x) ∧
        Nonempty (QFTWithBilinearTensorMap.{max v r} boundaryOps partitionFunction) ∧
        (∀ (𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)
          (𝒵' : QFTWithBilinearTensorMap.{h'} boundaryOps partitionFunction), Nonempty (𝒵.Iso 𝒵')) ∧
        (∀ 𝒵 : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction,
          CompactSpace 𝒵.Aut ∧ T2Space 𝒵.Aut ∧ IsTopologicalGroup 𝒵.Aut ∧
            ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
              𝒵.evolution.op f 𝒵.evolution.one))).topologicalClosure = fixedSubspace (𝒵.action B)) := by
  let _ := finalTopology classOf
  intro spatial disjointUnion cylinders kets boundaryOps symmetricLaws uL tw tr inv cap pent hex
  let partitionFunction := partitionFunction classOf reflection ζ onto invariant axioms
  exact ⟨partitionFunction, partitionFunction_apply classOf reflection ζ onto invariant axioms,
    symmetricLaws.unitary_reconstruction partitionFunction uL tw tr inv cap pent hex⟩

end Wormholes.GeometricAmplitude
