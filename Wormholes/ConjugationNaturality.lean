module

public import Wormholes.CylinderAntiunitary
public import Wormholes.GradedFactorization

/-!
# Naturality of 𝒯̂ under unitary isomorphisms of QFTs

A unitary family intertwining the bordism operators and preserving
1 ∈ ℂ carries the thermofield double to the thermofield double. If
the family also respects the tensor product, it intertwines the
contractions with these states. Their strong limits give 𝒯̂.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.KetBordisms

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders) (evolution' :
    EuclideanEvolution.{h'} spatial partitionFunction cylinders)
  (V : EuclideanEvolution.Factorization evolution disjointUnion) (V' : EuclideanEvolution.Factorization
    evolution' disjointUnion)
  (η : ∀ A, evolution.stateSpace A ≃ₗᵢ[ℂ] evolution'.stateSpace A)
  (hop : ∀ {A B} (f : bordisms.Hom A B) (x : evolution.stateSpace A), η B (evolution.op f x) =
    evolution'.op f (η A x))
  (hone : η spatial.empty evolution.one = evolution'.one)
  (hpure : ∀ A B (x : evolution.stateSpace A) (y : evolution.stateSpace B),
    η (disjointUnion.obj A B) (V.pure A B x y) = V'.pure A B (η A x) (η B y))

include hop hone in
/-- Intertwining the bordisms and preserving 1 preserves each cylinder state. -/
theorem cylinderState_natural (A : Obj) (s : ℝ) :
    η (disjointUnion.obj A (kets.bar A)) (kets.cylinderState evolution A s) = kets.cylinderState evolution'
      A s := by
  simp only [cylinderState, hop, hone]

include hop hone hpure in
/-- Unitary monoidal compatibility intertwines the forward contractions. -/
theorem contraction_natural (A : Obj) (s : ℝ) (x : evolution.stateSpace A) :
    η (kets.bar A) (kets.contraction evolution V A s x) = kets.contraction evolution' V' A s (η A x) := by
  apply ext_inner_left ℂ
  intro y'
  obtain ⟨y, rfl⟩ := (η (kets.bar A)).surjective y'
  rw [LinearIsometryEquiv.inner_map_map, kets.inner_contraction, kets.inner_contraction,
    ← hpure, ← kets.cylinderState_natural evolution evolution' η hop hone, LinearIsometryEquiv.inner_map_map]

include hop hone hpure in
/-- The reverse contractions obey the same unitary naturality law. -/
theorem reverseContraction_natural (A : Obj) (s : ℝ) (y : evolution.stateSpace (kets.bar A)) :
    η A (kets.reverseContraction evolution V A s y) =
      kets.reverseContraction evolution' V' A s (η (kets.bar A) y) := by
  apply ext_inner_left ℂ
  intro x'
  obtain ⟨x, rfl⟩ := (η A).surjective x'
  rw [LinearIsometryEquiv.inner_map_map, kets.inner_reverseContraction,
    kets.inner_reverseContraction, ← hpure, ← kets.cylinderState_natural evolution evolution' η hop hone,
    LinearIsometryEquiv.inner_map_map]

include hop hone hpure in
/-- The canonical antiunitary is natural under every unitary equivalence
intertwining the bordisms and preserving 1 ∈ ℂ and tensor products. -/
theorem antiunitary_natural (h : kets.Snake evolution V) (h' : kets.Snake evolution' V')
    (A : Obj) (x : evolution.stateSpace A) :
    η (kets.bar A) (kets.antiunitary evolution V h A x) = kets.antiunitary evolution' V' h' A (η A x) := by
  apply tendsto_nhds_unique
    ((η (kets.bar A)).continuous.continuousAt.tendsto.comp (kets.tendsto_contraction evolution V h A x))
  apply (kets.tendsto_contraction evolution' V' h' A (η A x)).congr'
  exact Eventually.of_forall fun s =>
    (kets.contraction_natural evolution evolution' V V' η hop hone hpure A s x).symm

section Symmetry

variable {evolution} (W : EuclideanEvolution.GradedFactorization evolution disjointUnion)

/-- The action of the symmetry group intertwines contractions of the cylinder states. -/
theorem contraction_symmetry (g : evolution.SymmetryGroup W.constraints)
    (A : Obj) (s : ℝ) (x : evolution.stateSpace A) :
    evolution.symmetryAction W.constraints (kets.bar A) g (kets.contraction evolution W.toFactorization A s x) =
      kets.contraction evolution W.toFactorization A s (evolution.symmetryAction W.constraints A g x) := by
  have H := (W.compatible_iff _).mp ((evolution.symmetrySystem W.constraints).operator_compatible g)
  exact kets.contraction_natural evolution evolution W.toFactorization W.toFactorization
    ((evolution.symmetrySystem W.constraints).operator g)
    (fun {_ _} f x => H.2.1 _ _ f x) H.1 H.2.2.2 A s x

/-- The reconstructed antiunitary already intertwines the entire full symmetry
group; this naturality need not be imposed as another defining constraint. -/
theorem antiunitary_symmetry (h : kets.Snake evolution W.toFactorization)
    (g : evolution.SymmetryGroup W.constraints) (A : Obj) (x : evolution.stateSpace A) :
    evolution.symmetryAction W.constraints (kets.bar A) g (kets.antiunitary evolution W.toFactorization h A x) =
      kets.antiunitary evolution W.toFactorization h A (evolution.symmetryAction W.constraints A g x) := by
  have H := (W.compatible_iff _).mp ((evolution.symmetrySystem W.constraints).operator_compatible g)
  exact kets.antiunitary_natural evolution evolution W.toFactorization W.toFactorization
    ((evolution.symmetrySystem W.constraints).operator g)
    (fun {_ _} f x => H.2.1 _ _ f x) H.1 H.2.2.2 h h A x

end Symmetry
end Wormholes.TracePairingData.KetBordisms
