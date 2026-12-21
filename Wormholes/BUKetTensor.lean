module

public import Wormholes.BUKetPair

/-!
# The ket of two nested coevaluations

For x ∶ A → B and y ∶ C → V form the ket with outputs B ⊔ V
and overline{A ⊔ C} using an isomorphism C̄ ⊔ Ā ≅ overline{A ⊔ C}.
We first compute with an arbitrary such isomorphism. Compatibility
of (3.31) with disjoint union will identify it in the application.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

set_option maxHeartbeats 35000
set_option synthInstance.maxHeartbeats 80000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))

def ketTensor (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    {A B C V : Obj}
    (x : bordisms.HSHom partitionFunction A B) (y : bordisms.HSHom partitionFunction C V) :
    bordisms.HSHom partitionFunction spatial.empty (disjointUnion.obj (disjointUnion.obj B V)
      (kets.bar (disjointUnion.obj A C))) :=
  symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty
    (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B V)) (ν A C))
      (boundaryOps.nestRelabel B (kets.bar A) V (kets.bar C)))
    (compose partitionFunction traceFolds _ _ _
      (disjointUnion.tensor partitionFunction _ _ _ _ (kets.ketHomUnitary partitionFunction A B x)
        (kets.ketHomUnitary partitionFunction C V y))
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.unitR
        spatial.empty) (spatial.emptyKet partitionFunction)))

variable {A B : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) (b : B.HSProjector)

def nestedCoevaluations :
    identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod (symmetricLaws.prod A B)
      (symmetricLaws.prod (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)) :=
  symmetricLaws.nestedState unitorLaws a (symmetricLaws.dualHSProjector a) b (symmetricLaws.dualHSProjector b)
    (symmetricLaws.coev a) (symmetricLaws.coev b)

variable (d : symmetricLaws.prod (symmetricLaws.dualObj b) (symmetricLaws.dualObj a) ⟶ symmetricLaws.dualObj
  (symmetricLaws.prodHSProjector a b))
  (hd : symmetricLaws.RealizesPost (ν A.obj B.obj) d)

include hd in
theorem nestedCoevaluations_ket :
    (emptyRep partitionFunction traceFolds spatial).outKet (symmetricLaws.nestedCoevaluations unitorLaws a b ≫
      symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod A B)) d) =
      symmetricLaws.ketTensor ν partitionFunction traceFolds a.ket b.ket := by
  have hr := symmetricLaws.realizesPost_comp _ _ _ _
    (symmetricLaws.realizesPost_nestMap a (symmetricLaws.dualHSProjector a) b (symmetricLaws.dualHSProjector b))
    (symmetricLaws.realizesPost_tensor (symmetricLaws.prodHSProjector a b) (symmetricLaws.prodHSProjector
      (symmetricLaws.dualHSProjector b) (symmetricLaws.dualHSProjector a))
      _ _ _ _ (symmetricLaws.realizesPost_ident _) hd)
  rw [nestedCoevaluations, nestedState, Category.assoc, Category.assoc, ← Category.assoc,
    symmetricLaws.outKet_comp_post (emptyRep partitionFunction traceFolds spatial) _ _ _ hr,
    (emptyRep partitionFunction traceFolds spatial).outKet_comp cylinders (symmetricLaws.prodHSProjector
      (emptyRep partitionFunction traceFolds spatial) (emptyRep partitionFunction traceFolds spatial)),
    symmetricLaws.outKet_post (emptyRep partitionFunction traceFolds spatial) (boundaryOps.unitR _) _ rfl]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, symmetricLaws.coev_ket, symmetricLaws.coev_ket]
  rfl

include hd in
theorem nestedCoevaluations_iff :
    symmetricLaws.nestedCoevaluations unitorLaws a b ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod A B)) d =
      symmetricLaws.coev (symmetricLaws.prodHSProjector a b) ↔
    symmetricLaws.ketTensor ν partitionFunction traceFolds a.ket b.ket =
      kets.ketHomUnitary partitionFunction _ _ (disjointUnion.tensor partitionFunction _ _ _ _ a.ket b.ket) := by
  rw [← (emptyRep partitionFunction traceFolds spatial).outKet_injective.eq_iff,
    symmetricLaws.nestedCoevaluations_ket unitorLaws ν a b d hd,
    symmetricLaws.coev_ket]
  exact Iff.rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
