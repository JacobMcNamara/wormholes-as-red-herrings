module

public import Wormholes.BUPreMultiplier
public import Wormholes.BUBarTensorKets

/-!
# Naturality of the conjugation comparison in 𝒞_BU^vN

Assume that the isomorphisms μ identify the disjoint union of two
conjugate bordisms with the conjugate of their disjoint union.
Using the gluing and unit identities, we prove naturality for all
morphisms in 𝒞_BU^vN. It suffices to test the equality on disjoint
unions of positive cylinders.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option maxRecDepth 4500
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

section Operators

variable {A B C V X Y : Obj}

/-- The tensor product in 𝒞_BU^vN with A, B, C and V given as spatial manifolds. -/
abbrev doubleTensor (T : vNHom partitionFunction traceFolds A B) (W : vNHom partitionFunction traceFolds C V) :
    vNHom partitionFunction traceFolds (disjointUnion.obj A C) (disjointUnion.obj B V) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing
    (W := ⟨A⟩) (X := ⟨B⟩) (W' := ⟨C⟩) (X' := ⟨V⟩) T W

theorem doubleTensor_apply (T : vNHom partitionFunction traceFolds A B)
    (W : vNHom partitionFunction traceFolds C V)
    (x : bordisms.HSHom partitionFunction X A) (y : bordisms.HSHom partitionFunction Y C) :
    (doubleTensor symmetricLaws partitionFunction traceFolds T W).val (disjointUnion.obj X Y)
      (disjointUnion.tensor partitionFunction _ _ _ _ x y) =
      disjointUnion.tensor partitionFunction _ _ _ _ (T.val X x) (W.val Y y) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.product_tensor partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing T.property W.property x y

include hμ in
theorem conjugateVn_tensor_apply (T : vNHom partitionFunction traceFolds A B)
    (W : vNHom partitionFunction traceFolds C V)
    (x : bordisms.HSHom partitionFunction (kets.bar X) (kets.bar A)) (y : bordisms.HSHom partitionFunction
      (kets.bar Y) (kets.bar C)) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ (μ B V)
        ((doubleTensor symmetricLaws partitionFunction traceFolds (conjugateVn symmetricLaws unitorLaws
          partitionFunction traceFolds T) (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds
          W)).val
          (disjointUnion.obj (kets.bar X) (kets.bar Y)) (disjointUnion.tensor partitionFunction _ _ _ _ x y)) =
      (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (doubleTensor symmetricLaws
        partitionFunction traceFolds T W)).val (disjointUnion.obj (kets.bar X) (kets.bar Y))
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ (μ A C)
          (disjointUnion.tensor partitionFunction _ _ _ _ x y)) := by
  obtain ⟨a, rfl⟩ := (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A).surjective x
  obtain ⟨b, rfl⟩ := (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds Y C).surjective y
  rw [doubleTensor_apply, conjugateVn_apply, conjugateVn_apply]
  apply (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (μ X Y) _).injective
  rw [← preUnitary_postUnitary symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction traceFolds,
    hsConjugation_tensor symmetricLaws unitorLaws partitionFunction traceFolds μ hμ,
    preUnitary_multiplier symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction
      traceFolds, ← preUnitary_postUnitary symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction
      traceFolds,
    hsConjugation_tensor symmetricLaws unitorLaws partitionFunction traceFolds μ hμ, conjugateVn_apply,
      doubleTensor_apply]

end Operators

include hμ in
/-- The given comparison on geometric kets is natural on the whole
double commutant. -/
theorem barVnFunctor_tensor {A B C V : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B) (g : C ⟶ V) :
    symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
        ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f)
          ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map g) ≫
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (μ B.obj V.obj) =
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (μ A.obj C.obj) ≫
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f g) := by
  apply Subtype.ext
  apply inBicommutant_ext_cyl partitionFunction traceFolds cylinders _ _
  · intro t ht
    rw [symmetricLaws.coherent.cylinder _ _ t ht, ← disjointUnion.tensor_ket]
    dsimp only [barVnFunctor, BoundaryOps.KetBoundaryIsos.postArrow,
      TensorData.PartialComposition.vNTensorMap]
    exact conjugateVn_tensor_apply symmetricLaws unitorLaws partitionFunction traceFolds μ hμ (A := A.obj)
      (B := B.obj)
      (C := C.obj) (V := V.obj) (X := A.obj) (Y := C.obj) f g
      (bordisms.ket partitionFunction (cylinders.cyl (kets.bar A.obj) t)) (bordisms.ket partitionFunction
        (cylinders.cyl (kets.bar C.obj) t))
  · exact Subtype.property _
  · exact Subtype.property _

end Wormholes.TracePairingData.CBU
