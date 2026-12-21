module

public import Wormholes.BUBarFunctor
public import Wormholes.BUBarDoubleFunctor
public import Wormholes.BUConjugateImage

/-!
# Conjugation of projections and sectors

On one-term Hilbert sums the functor agrees with conjugation in
𝒞_BU^vN. For a Hilbert–Schmidt projection its conjugate therefore
agrees with its transpose. This identifies the conjugate of each
sector in the decomposition of ⟨⟨A | B⟩⟩.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : ProjectorImage bordisms partitionFunction traceFolds}

/-- The only matrix entry of a conjugated one-term arrow is its geometric conjugate. -/
theorem barSumMap_amplify {A B : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B) :
    barSumMap symmetricLaws unitorLaws (BUSum.amplify.{w} f) =
      BUSum.amplify.{w} ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map f) := by
  apply BUSum.entry_ext
  intro i j
  cases i
  cases j
  refine (barSumMap_entry symmetricLaws unitorLaws (BUSum.amplify.{w} f) PUnit.unit PUnit.unit).trans ?_
  exact (congrArg (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (A := A.obj) (B := B.obj))
    (BUSum.compress_amplify.{w} f)).trans
      (BUSum.compress_amplify.{w} ((barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        f)).symm

theorem barVnFunctor_projector (x : X.HSProjector) :
    (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map (baseMap (𝟙 X)) =
      baseMap (𝟙 (symmetricLaws.dualObj x)) := by
  have hx : baseMap (𝟙 X) = vNOfHS partitionFunction traceFolds x.ket := Subtype.ext x.eq.symm
  rw [barVnFunctor_map, hx, conjugateVn_regular]
  exact Subtype.ext (conjugate_projector symmetricLaws unitorLaws x)

/-- The support projection is exactly the projection used in the earlier dual construction. -/
theorem barObject_ofProjector (x : X.HSProjector) :
    barObject symmetricLaws unitorLaws (ofProjector.{w} X) = ofProjector.{w} (symmetricLaws.dualObj x) := by
  have hp : barSumMap symmetricLaws unitorLaws (BUSum.amplify.{w} (baseMap (𝟙 X))) =
      BUSum.amplify.{w} (baseMap (𝟙 (symmetricLaws.dualObj x))) := by
    rw [barSumMap_amplify, barVnFunctor_projector symmetricLaws unitorLaws x]
    rfl
  unfold barObject ofProjector
  rw [CBU.mk.injEq]
  exact ⟨rfl, heq_of_eq hp⟩

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index)

/-- The representative of the conjugate sector is unitarily isomorphic to the
conjugate of the chosen representative. -/
def barSectorIso :
    sector.{w} sectors (symmetricLaws.dualSectorIndex sectors i) ≅ barObject symmetricLaws unitorLaws
      (sector.{w} sectors i) :=
  conjugateSectorIso.{w} symmetricLaws sectors i ≪≫
    eqToIso (barObject_ofProjector.{w} symmetricLaws unitorLaws (repHSProjector cylinders sectors i)).symm

private theorem retarget_unitary {A B C : CBU.{w} bordisms partitionFunction traceFolds} (e : A ≅ B) (h : B = C)
    (he : e.inv = dagger e.hom) :
    (e ≪≫ eqToIso h).inv = dagger (e ≪≫ eqToIso h).hom := by
  subst C
  simpa using he

theorem barSectorIso_unitary :
    (barSectorIso.{w} symmetricLaws unitorLaws sectors i).inv = dagger (barSectorIso.{w} symmetricLaws
      unitorLaws sectors i).hom :=
  retarget_unitary _ _ (conjugateSectorIso_unitary.{w} symmetricLaws sectors i)

end Wormholes.TracePairingData.CBU
