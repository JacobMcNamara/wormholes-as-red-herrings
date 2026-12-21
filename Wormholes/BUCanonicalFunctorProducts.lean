module

public import Wormholes.BUCanonicalFunctor
public import Wormholes.BUTensorEmbedding
public import Wormholes.BUSimpleTensorUnit
public import Wormholes.UnitArrows

/-!
# Unitary isomorphisms, disjoint union and closed manifolds in 𝒞_BU

The action of a boundary isomorphism is postcomposition. Disjoint
union acts on kets by disjoint union of bordisms. For a closed
manifold M we have |M⟩ = ζ(M)|∅⟩ (§5.2), and composition with
|∅⟩ is the identity.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBU CBUvN

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) {A B X Y : Obj}

attribute [local irreducible] tensor tensorMap

set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 60000

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

theorem canonicalFunctor_scalar (spatial : bordisms.SpatialData) (f : bordisms.Hom spatial.empty spatial.empty) :
    (canonicalFunctor.{w} partitionFunction traceFolds).map f = partitionFunction.ζ (spatial.closed f) • 𝟙
      ((canonicalFunctor.{w} partitionFunction traceFolds).obj spatial.empty) := by
  change embedding.{w}.map (X := d[spatial.empty]) (Y := d[spatial.empty]) _ =
    partitionFunction.ζ (spatial.closed f) • 𝟙 (embedding.{w}.obj d[spatial.empty])
  rw [← embedding.map_id, ← embedding.map_smul]
  apply congrArg embedding.map
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext
  intro x
  change compose partitionFunction traceFolds X spatial.empty spatial.empty (bordisms.ket partitionFunction
    f) x = partitionFunction.ζ (spatial.closed f) • x
  rw [spatial.ket_closed_eq, map_smul, smul_apply]
  exact congrArg (partitionFunction.ζ (spatial.closed f) • ·) (spatial.unit_left partitionFunction traceFolds x)

theorem canonicalFunctor_nonzero (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData) :
    ¬ Limits.IsZero ((canonicalFunctor.{w} partitionFunction traceFolds).obj spatial.empty) :=
  fun h => (tensorUnit_simple.{w} cylinders spatial partitionFunction traceFolds).1
    (h.eq_of_src (𝟙 ((canonicalFunctor.{w} partitionFunction traceFolds).obj spatial.empty)) 0)

attribute [local irreducible] embedding

def ofBoundaryIso (u : boundaryOps.Iso A B) :
    (canonicalFunctor.{w} partitionFunction traceFolds).obj A ⟶
      (canonicalFunctor.{w} partitionFunction traceFolds).obj B :=
  embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds u)

theorem ofBoundaryIso_unitary (u : boundaryOps.Iso A B) :
    IsUnitary (ofBoundaryIso.{w} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) symmetricLaws u) :=
  embedding.map_isUnitary ((symmetricLaws.ketBoundaryIsos.postIso partitionFunction symmetricLaws.glue
    traceFolds u).isUnitary_hom_iff.mpr
    (symmetricLaws.ketBoundaryIsos.postIso_unitary partitionFunction symmetricLaws.glue traceFolds u).symm)

theorem canonicalFunctor_post (u : boundaryOps.Iso B X) (f : bordisms.Hom A B) :
    (canonicalFunctor.{w} partitionFunction traceFolds).map (boundaryOps.post u f) =
      (canonicalFunctor.{w} partitionFunction traceFolds).map f ≫ ofBoundaryIso symmetricLaws u := by
  change embedding.{w}.map (X := d[A]) (Y := d[X]) (vNOfHS partitionFunction traceFolds (bordisms.ket
    partitionFunction (boundaryOps.post u f))) =
    embedding.{w}.map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds (bordisms.ket
      partitionFunction f)) ≫
      embedding.{w}.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds u)
  rw [← embedding.map_comp]
  apply congrArg embedding.map
  apply Subtype.ext
  rw [← symmetricLaws.ketBoundaryIsos.postFamily_ket partitionFunction u f]
  exact multiplier_regularL_family partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.postArrow
    partitionFunction symmetricLaws.glue traceFolds u).property (bordisms.ket partitionFunction f)

attribute [local irreducible] CBU.instCategory

theorem canonicalFunctor_pair (f : bordisms.Hom A B) (g : bordisms.Hom X Y) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
      ((canonicalFunctor.{w} partitionFunction traceFolds).map f) ((canonicalFunctor.{w} partitionFunction
      traceFolds).map g) ≫
      (embeddingTensor symmetricLaws d[B] d[Y]).hom =
    (embeddingTensor symmetricLaws d[A] d[X]).hom ≫ (canonicalFunctor.{w} partitionFunction traceFolds).map
      (disjointUnion.pair f g) := by
  have e := embeddingTensor_natural.{w} symmetricLaws (A := d[A]) (B := d[B]) (C := d[X]) (V := d[Y])
    (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f))
      (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction g))
  have p : symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing
      (W := d[A]) (X := d[B]) (W' := d[X]) (X' := d[Y])
      (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f))
        (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction g)) =
      vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction (disjointUnion.pair f g)) :=
    Subtype.ext (symmetricLaws.ketBoundaryIsos.partialComposition.product_ket partitionFunction traceFolds
      symmetricLaws.tensorGlue f g)
  rw [p] at e
  exact e

end Wormholes.TracePairingData.CBU
