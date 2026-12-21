module

public import Wormholes.BUBarTensor
public import Wormholes.BUBarSwap
public import Wormholes.ConjugateKetBoundary

/-!
# Order of the factors in the comparison for conjugation

Precomposing the order-reversing comparison with the symmetry of
disjoint union gives the order-preserving comparison, and conversely.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

set_option maxRecDepth 4500

section Reversing

include hμ in
/-- Naturality after the two conjugate factors have been exchanged. -/
theorem barVnFunctor_tensor_reversed {A B C V : CBUvN bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : C ⟶ V) :
    symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
        ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map g)
          ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f) ≫
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.comp (μ B.obj V.obj) (boundaryOps.swap (kets.bar V.obj) (kets.bar B.obj))) =
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.comp (μ A.obj C.obj) (boundaryOps.swap (kets.bar C.obj) (kets.bar A.obj))) ≫
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f g) := by
  have hs := vNTensorMap_swap symmetricLaws partitionFunction traceFolds ((barVnFunctor symmetricLaws
    unitorLaws partitionFunction traceFolds).map g)
    ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f)
  have hn := barVnFunctor_tensor symmetricLaws unitorLaws partitionFunction traceFolds μ hμ f g
  dsimp only [barVnFunctor] at hs hn ⊢
  rw [symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts,
    symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts, ← Category.assoc, hs, Category.assoc, hn,
    Category.assoc]

end Reversing

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

include boundaryGeometry hν in
theorem barTensor_ordered_of_reversed {A B C V : Obj} (f : bordisms.Hom A B) (g : bordisms.Hom C V) :
    boundaryOps.post (boundaryOps.comp (ν B V) (boundaryOps.swap (kets.bar B) (kets.bar V)))
      (boundaryOps.pre (boundaryOps.comp (ν A C) (boundaryOps.swap (kets.bar A) (kets.bar C)))
        (disjointUnion.pair (symmetricLaws.glue.conj f) (symmetricLaws.glue.conj g))) =
          symmetricLaws.glue.conj (disjointUnion.pair f g) := by
  rw [boundaryGeometry.action.simultaneous_comp, boundaryGeometry.swap, hν]

include boundaryGeometry hν in
/-- Naturality of the order-reversing comparison for pairs of
bordisms implies naturality for all morphisms in 𝒞_BU^vN. -/
theorem barVnFunctor_of_reversed {A B C V : CBUvN bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : C ⟶ V) :
    symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
        ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map g)
          ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f) ≫
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (ν B.obj V.obj) =
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (ν A.obj C.obj) ≫
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f g) := by
  have he := barVnFunctor_tensor_reversed symmetricLaws unitorLaws partitionFunction traceFolds
    (fun X Y => boundaryOps.comp (ν X Y) (boundaryOps.swap (kets.bar X) (kets.bar Y)))
    (fun a b => barTensor_ordered_of_reversed symmetricLaws boundaryGeometry ν hν a b) f g
  dsimp only [barVnFunctor] at he ⊢
  simpa only [boundaryGeometry.carrier.comp_assoc, boundaryGeometry.carrier.swap_invol,
    boundaryGeometry.carrier.comp_ident] using he

end Wormholes.TracePairingData.CBU
