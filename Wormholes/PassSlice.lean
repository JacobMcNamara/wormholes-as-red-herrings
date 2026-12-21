module

public import Wormholes.InsertionOnRight
public import Wormholes.PartialTraceAgainstMorphisms

/-!
# The adjoint identity after slicing by any supported spectator arrow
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

theorem pass_slice (T : ∀ a, sectors.Resolution (Y a))
    (hv : symmetricLaws.DualityTensorIdentity v k) (hv' : symmetricLaws.DualityTensorIdentity v' k)
    (u : V' ⟶ V) (r : symmetricLaws.prod K J ⟶ O) (a b : κ)
    (f : J ⟶ symmetricLaws.prod V (Y a)) (g : O ⟶ symmetricLaws.prod V' (Y b)) :
    A.move a b (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T (A.withFactor a) b
      (symmetricLaws.partialTraceAgainst (y b) (y (A.withFactor a)) v' u
        (imageDagger partitionFunction traceFolds g ≫ A.passFirst k v j o r a f))) =
      diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a (A.withDual b)
        (symmetricLaws.partialTraceAgainst (y (A.withDual b)) (y a) v' u
          (imageDagger partitionFunction traceFolds (A.passSecond k v' j o r b g) ≫ f)) := by
  rw [symmetricLaws.partialTraceAgainst_product _ _ _ o, symmetricLaws.partialTraceAgainst_product _ _ _ j,
    ← A.passFirst_external k v v' j o hv hv', A.dualizeFirstOutput_passFirst, A.dualizeFirstOutput_passSecond]
  exact A.eval_insertDual T (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v'))
    (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v'))
    (symmetricLaws.spectatorRef j k v' r) a b _ _


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
