module

public import Wormholes.BUBarDoubleFunctor
public import Wormholes.BUKetExchange
public import Wormholes.BUImageEmbedding
public import Wormholes.CupNaturality

/-!
# Transposing a supported arrow between represented projections

Reflected conjugation reverses composition and exchanges the two
support equations. Its restriction agrees with conjugation of the
dagger on the underlying double-commutant arrows. The completed
folding identity then slides any such arrow through the coevaluation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A B : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) (b : B.HSProjector)
    (f : A ⟶ B)

/-- The transpose on supported arrows uses the original represented
dual objects and the reflected conjugate of the arrow ket. -/
def imageTranspose : symmetricLaws.dualObj b ⟶ symmetricLaws.dualObj a :=
  (symmetricLaws.dualHSProjector b).ketHom (symmetricLaws.dualHSProjector a)
    (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A.obj B.obj (a.outKet f))
    (by
      erw [symmetricLaws.dualHSProjector_ket, ← daggerConjugate_end symmetricLaws unitorLaws partitionFunction
        traceFolds, ← daggerConjugate_comp,
        b.support_in cylinders f _ (a.outKet_regular f)])
    (by
      erw [symmetricLaws.dualHSProjector_ket, ← daggerConjugate_end symmetricLaws unitorLaws partitionFunction
        traceFolds, ← daggerConjugate_comp,
        a.outKet_compose_ket cylinders f])

theorem imageTranspose_ket :
    (symmetricLaws.dualHSProjector b).outKet (imageTranspose symmetricLaws unitorLaws a b f) =
      daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A.obj B.obj (a.outKet f) :=
  (symmetricLaws.dualHSProjector b).outKet_ketHom _ cylinders _ _ _

theorem baseMap_imageTranspose :
    baseMap (imageTranspose symmetricLaws unitorLaws a b f) =
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (baseMap (imageDagger
        partitionFunction traceFolds f)) := by
  have hd : baseMap (imageDagger partitionFunction traceFolds f) =
      vNOfHS partitionFunction traceFolds (b.outKet (imageDagger partitionFunction traceFolds f)) :=
    Subtype.ext (b.outKet_regular _).symm
  rw [barVnFunctor_map, hd, conjugateVn_regular, a.outKet_dagger cylinders b,
    hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_dagger,
    bordisms.dagger_invol]
  rfl

theorem coev_transpose :
    symmetricLaws.coev a ≫ symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj a)) =
      symmetricLaws.coev b ≫ symmetricLaws.tensorMap (𝟙 B) (imageTranspose symmetricLaws unitorLaws a b f) := by
  apply (emptyRep partitionFunction traceFolds spatial).outKet_injective
  rw [symmetricLaws.coev_post a b, symmetricLaws.ketMorphism_ket,
    (emptyRep partitionFunction traceFolds spatial).outKet_comp cylinders (symmetricLaws.prodHSProjector b
      (symmetricLaws.dualHSProjector b)), symmetricLaws.coev_ket]
  unfold BoundaryOps.SymmetricLaws.tensorMap
  rw [symmetricLaws.outKet_tensor, b.outKet_id cylinders, imageTranspose_ket]
  erw [ketHom_partial_comp_conjugate symmetricLaws unitorLaws partitionFunction traceFolds, b.idem cylinders,
    b.support_in cylinders f _ (a.outKet_regular f)]

end Wormholes.TracePairingData.CBU
