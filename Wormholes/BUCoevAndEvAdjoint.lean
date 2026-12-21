module

public import Wormholes.BUProjectorImageTranspose
public import Wormholes.BUCoevSum
public import Wormholes.BUEvAdjointSum
public import Wormholes.BUCoevFromSummands

/-!
# Constructing coev_X and ev_X† from a finite sum of simple objects

Decompose X into simple objects. In each summand take the maps
of (8.9), then include the summand and its conjugate in X and X̄.
The resulting maps satisfy the transpose identities for morphisms.
For the image of a Hilbert–Schmidt projector they agree with the
maps defined using the ket of the projector.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

namespace SectorResolution

variable (d : SectorResolution X) (e : SectorResolution Y)
  [Fintype d.occurrences] [Fintype e.occurrences]

def resolvedCoev : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ barObject symmetricLaws unitorLaws X :=
  d.coevSum symmetricLaws unitorLaws (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector
    cylinders i.val.minimal))

def resolvedEvAdjoint : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws
    X ⊠ X :=
  d.evAdjointSum symmetricLaws unitorLaws (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws
    (i.val.obj.hsProjector cylinders i.val.minimal))

private def CoevTranspose (L M : CBU.{w} bordisms partitionFunction traceFolds)
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ L ⊠ barObject symmetricLaws unitorLaws L)
    (c' : tensorUnit spatial partitionFunction traceFolds ⟶ M ⊠ barObject symmetricLaws unitorLaws M) : Prop :=
  ∀ g : L ⟶ M, c ≫ (g ⊠ₘ 𝟙 _) = c' ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger g))

private theorem geometric_coev_transpose (a : A.HSProjector) (b : B.HSProjector) :
    CoevTranspose symmetricLaws unitorLaws (ofProjector.{w} A) (ofProjector B)
      (barCoev symmetricLaws unitorLaws a) (barCoev symmetricLaws unitorLaws b) := by
  intro g
  exact barCoev_slide symmetricLaws unitorLaws a b g

private theorem sum_coev_transpose
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (c' : ∀ j : e.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} j.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector j.val.obj))
    (h : ∀ (i : d.occurrences) (j : e.occurrences),
      CoevTranspose symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (ofProjector j.val.obj) (c i) (c' j)) :
    CoevTranspose symmetricLaws unitorLaws X Y (d.coevSum symmetricLaws unitorLaws c)
      (e.coevSum symmetricLaws unitorLaws c') := by
  intro f
  exact coevSum_slide symmetricLaws unitorLaws d e c c' (fun i j g => h i j g) f

private theorem resolved_coev_transpose :
    CoevTranspose symmetricLaws unitorLaws X Y (d.resolvedCoev symmetricLaws unitorLaws)
      (e.resolvedCoev symmetricLaws unitorLaws) := by
  unfold resolvedCoev
  exact sum_coev_transpose symmetricLaws unitorLaws d e
    (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun j => barCoev symmetricLaws unitorLaws (j.val.obj.hsProjector cylinders j.val.minimal))
    (fun i j => geometric_coev_transpose.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders
      i.val.minimal)
      (j.val.obj.hsProjector cylinders j.val.minimal))

theorem resolvedCoev_slide (f : X ⟶ Y) :
    d.resolvedCoev symmetricLaws unitorLaws ≫ (f ⊠ₘ 𝟙 _) =
      e.resolvedCoev symmetricLaws unitorLaws ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger f)) :=
  resolved_coev_transpose symmetricLaws unitorLaws d e f

private theorem recover
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ barObject symmetricLaws unitorLaws X)
    (h : ∀ i : d.occurrences, CoevTranspose symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) X (c i) b) :
    d.coevSum symmetricLaws unitorLaws c = b :=
  d.redirectSumUnitary_coev symmetricLaws unitorLaws c b (fun i => h i i.val.inclusion)

theorem resolvedCoev_geometric (a : A.HSProjector)
    (r : SectorResolution (ofProjector.{w} A)) [Fintype r.occurrences] :
    r.resolvedCoev symmetricLaws unitorLaws = barCoev symmetricLaws unitorLaws a := by
  unfold resolvedCoev
  exact r.recover symmetricLaws unitorLaws (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector
    cylinders i.val.minimal)) (barCoev symmetricLaws unitorLaws a)
    (fun i => geometric_coev_transpose.{w} symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders
      i.val.minimal) a)

private def EvAdjointTranspose (L M : CBU.{w} bordisms partitionFunction traceFolds)
    (c : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws L ⊠ L)
    (c' : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws M ⊠ M) : Prop :=
  ∀ g : L ⟶ M, c ≫ (𝟙 _ ⊠ₘ g) = c' ≫ (barMap symmetricLaws unitorLaws (dagger g) ⊠ₘ 𝟙 _)

private theorem geometric_evAdjoint_transpose (a : A.HSProjector) (b : B.HSProjector) :
    EvAdjointTranspose symmetricLaws unitorLaws (ofProjector.{w} A) (ofProjector B)
      (barEvAdjoint symmetricLaws unitorLaws twistLaws a) (barEvAdjoint symmetricLaws unitorLaws twistLaws
      b) := by
  intro g
  exact barEvAdjoint_slide symmetricLaws unitorLaws twistLaws a b g

private theorem sum_evAdjoint_transpose
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (c' : ∀ j : e.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} j.val.obj) ⊠ ofProjector j.val.obj)
    (h : ∀ (i : d.occurrences) (j : e.occurrences),
      EvAdjointTranspose symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) (ofProjector j.val.obj) (c i)
        (c' j)) :
    EvAdjointTranspose symmetricLaws unitorLaws X Y (d.evAdjointSum symmetricLaws unitorLaws c)
      (e.evAdjointSum symmetricLaws unitorLaws c') := by
  intro f
  exact evAdjointSum_slide symmetricLaws unitorLaws d e c c' (fun i j g => h i j g) f

private theorem resolved_evAdjoint_transpose :
    EvAdjointTranspose symmetricLaws unitorLaws X Y (d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws)
      (e.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws) := by
  unfold resolvedEvAdjoint
  exact sum_evAdjoint_transpose symmetricLaws unitorLaws d e
    (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal))
    (fun j => barEvAdjoint symmetricLaws unitorLaws twistLaws (j.val.obj.hsProjector cylinders j.val.minimal))
    (fun i j => geometric_evAdjoint_transpose.{w} symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector
      cylinders i.val.minimal)
      (j.val.obj.hsProjector cylinders j.val.minimal))

theorem resolvedEvAdjoint_slide (f : X ⟶ Y) :
    d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws ≫ (𝟙 _ ⊠ₘ f) =
      e.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws ≫ (barMap symmetricLaws unitorLaws
        (dagger f) ⊠ₘ 𝟙 _) :=
  resolved_evAdjoint_transpose symmetricLaws unitorLaws twistLaws d e f

private theorem recoverEvAdjoint
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws X ⊠ X)
    (h : ∀ i : d.occurrences, EvAdjointTranspose symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) X
      (c i) b) :
    d.evAdjointSum symmetricLaws unitorLaws c = b :=
  d.redirectSumUnitary_evAdjoint symmetricLaws unitorLaws c b (fun i => h i i.val.inclusion)

theorem resolvedEvAdjoint_geometric (a : A.HSProjector)
    (r : SectorResolution (ofProjector.{w} A)) [Fintype r.occurrences] :
    r.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws = barEvAdjoint symmetricLaws unitorLaws twistLaws
      a := by
  unfold resolvedEvAdjoint
  exact r.recoverEvAdjoint symmetricLaws unitorLaws (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws
    (i.val.obj.hsProjector cylinders i.val.minimal)) (barEvAdjoint symmetricLaws unitorLaws twistLaws a)
    (fun i => geometric_evAdjoint_transpose.{w} symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector
      cylinders i.val.minimal) a)

theorem resolvedCoev_independent (d' : SectorResolution X) [Fintype d'.occurrences] :
    d.resolvedCoev symmetricLaws unitorLaws = d'.resolvedCoev symmetricLaws unitorLaws := by
  simpa only [dagger_id, barMap_id, tensorMap_id, Category.comp_id] using
    resolvedCoev_slide symmetricLaws unitorLaws d d' (𝟙 X)

theorem resolvedEvAdjoint_independent (d' : SectorResolution X) [Fintype d'.occurrences] :
    d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws = d'.resolvedEvAdjoint symmetricLaws unitorLaws
      twistLaws := by
  simpa only [dagger_id, barMap_id, tensorMap_id, Category.comp_id] using
    resolvedEvAdjoint_slide symmetricLaws unitorLaws twistLaws d d' (𝟙 X)

end SectorResolution
end Wormholes.TracePairingData.CBU
