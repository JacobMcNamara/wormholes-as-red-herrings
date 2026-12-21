module

public import Wormholes.BUBarEquivalence
public import Wormholes.BUImageBarMap
public import Wormholes.BUImagePost

/-!
# Geometric double conjugation on a represented projection

On a one-term sum the double identification acts by geometric
postcomposition. Restricting its source and transporting the two
conjugate supports therefore recovers the represented double arrow.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

private theorem retarget_twice {C : Type*} [Category* C] (T : C ⥤ C)
    {W X Y V : C} (h : X = Y) (k : T.obj Y = V)
    (f : W ⟶ T.obj X) (g : W ⟶ V) (he : HEq f g) :
    f ≫ T.map (eqToIso h).hom ≫ (eqToIso k).hom = g := by
  subst Y V
  simpa using eq_of_heq he

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- On a single summand the geometric square amplifies the double identification. -/
theorem barSumUnitary_singleton (B : CBUvN bordisms partitionFunction traceFolds) :
    barSumUnitary symmetricLaws (BUSum.singleton.{w} B) =
      BUSum.amplify.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.double B.obj)) := by
  apply BUSum.arrow_ext
  intro V x
  apply lp.ext
  rfl

/-- After identifying both conjugate supports, the geometric square is the
embedding of the arrow realizing the double identification on the source. -/
theorem geometricBarComponent_image {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector)
    (d : A ⟶ symmetricLaws.dualObj (symmetricLaws.dualHSProjector a)) (hd : symmetricLaws.RealizesPost
      (boundaryOps.double A.obj) d) :
    geometricBarComponent.{w} symmetricLaws unitorLaws (ofProjector A) ≫
      barMap symmetricLaws unitorLaws (imageBarIso symmetricLaws unitorLaws a).hom ≫
        (imageBarIso symmetricLaws unitorLaws (symmetricLaws.dualHSProjector a)).hom = imageMap d := by
  have h := barObject_ofProjector.{w} symmetricLaws unitorLaws a
  have k := barObject_ofProjector.{w} symmetricLaws unitorLaws (symmetricLaws.dualHSProjector a)
  refine retarget_twice (barFunctor symmetricLaws unitorLaws) h k
    (geometricBarComponent symmetricLaws unitorLaws (ofProjector A)) (imageMap d) ?_
  refine heq_of_val_heq rfl ((congrArg (barObject symmetricLaws unitorLaws) h).trans k) _ _ (heq_of_eq ?_)
  rw [geometricBarSquare_val]
  exact (congrArg (fun g => (ofProjector.{w} A).projector ≫ g)
    (barSumUnitary_singleton symmetricLaws (baseObject A))).trans
      (imagePost_src.{w} symmetricLaws (X := A) (Y := symmetricLaws.dualObj (symmetricLaws.dualHSProjector a))
        (v := boundaryOps.double A.obj) hd).symm

end Wormholes.TracePairingData.CBU
