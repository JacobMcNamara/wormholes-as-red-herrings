module

public import Wormholes.TensorInsertion
public import Wormholes.TensorDualNaturality

/-!
# Act on one factor while retaining an arbitrary spectator
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}

namespace TensorInsertion
variable (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  {V V' J O J' O' : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (v' : V'.HSProjector)
  (j : J.HSProjector) (o : O.HSProjector) (j' : J'.HSProjector) (o' : O'.HSProjector)

/-- To act on the second tensor factor of V ⊗ Yₐ, move V to the
input by partial duality, apply the first map and invert the duality. -/
def passFirst (r : symmetricLaws.prod K J ⟶ O) (a : κ) (f : J ⟶ symmetricLaws.prod V (Y a)) :
    O ⟶ symmetricLaws.prod V (Y (A.withFactor a)) :=
  symmetricLaws.undoDualizeFirstOutput (y (A.withFactor a)) v o
    (A.insertHom (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
      (symmetricLaws.spectatorRef j k v r) a (symmetricLaws.dualizeFirstOutput (y a) v j f))

def passSecond (r : symmetricLaws.prod K J ⟶ O) (b : κ) (g : O ⟶ symmetricLaws.prod V (Y b)) :
    J ⟶ symmetricLaws.prod V (Y (A.withDual b)) :=
  symmetricLaws.undoDualizeFirstOutput (y (A.withDual b)) v j
    (A.insertDualHom (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
      (symmetricLaws.spectatorRef j k v r) b (symmetricLaws.dualizeFirstOutput (y b) v o g))

theorem dualizeFirstOutput_passFirst (r : symmetricLaws.prod K J ⟶ O) (a : κ) (f : J ⟶ symmetricLaws.prod V
    (Y a)) :
    symmetricLaws.dualizeFirstOutput (y (A.withFactor a)) v o (A.passFirst k v j o r a f) =
    A.insertHom (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
      (symmetricLaws.spectatorRef j k v r) a (symmetricLaws.dualizeFirstOutput (y a) v j f) := by
  rw [passFirst, symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput]

theorem dualizeFirstOutput_passSecond (r : symmetricLaws.prod K J ⟶ O) (b : κ) (g : O ⟶ symmetricLaws.prod V
    (Y b)) :
    symmetricLaws.dualizeFirstOutput (y (A.withDual b)) v j (A.passSecond k v j o r b g) =
    A.insertDualHom (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
      (symmetricLaws.spectatorRef j k v r) b (symmetricLaws.dualizeFirstOutput (y b) v o g) := by
  rw [passSecond, symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput]

/-- Changes of the spectator commute with the first operation. -/
theorem passFirst_external (hv : symmetricLaws.DualityTensorIdentity v k)
    (hv' : symmetricLaws.DualityTensorIdentity v' k)
    (u : V ⟶ V') (r : symmetricLaws.prod K J ⟶ O) (a : κ) (f : J ⟶ symmetricLaws.prod V (Y a)) :
    A.passFirst k v' j o r a (f ≫ symmetricLaws.tensorMap u (𝟙 (Y a))) =
      A.passFirst k v j o r a f ≫ symmetricLaws.tensorMap u (𝟙 (Y (A.withFactor a))) := by
  have h := A.natural (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v')) (symmetricLaws.prodHSProjector o
      (symmetricLaws.dualHSProjector v'))
    (symmetricLaws.spectatorRef j k v r) (symmetricLaws.spectatorRef j k v' r)
    (symmetricLaws.idTensorDual v v' j u) (symmetricLaws.idTensorDual v v' o u)
    (symmetricLaws.spectatorRef_natural v v' j o k hv hv' u r) a (symmetricLaws.dualizeFirstOutput (y a) v j f)
  rw [← symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput (y (A.withFactor a)) v' o
    (A.passFirst k v j o r a f ≫ symmetricLaws.tensorMap u (𝟙 (Y (A.withFactor a)))),
    symmetricLaws.dualizeFirstOutput_idTensorDual, A.dualizeFirstOutput_passFirst]
  unfold passFirst
  rw [symmetricLaws.dualizeFirstOutput_idTensorDual, h]


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
