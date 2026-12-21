module

public import Wormholes.BUResolvedBalance
public import Wormholes.BUResolvedTrace
public import Wormholes.BUSimpleTensorUnit

/-!
# The standard solution of the conjugate equations (8.9)

For finite-dimensional X choose a decomposition into simple objects
to construct coev_X and ev_X†. The two maps are independent of that
choice, so each identity can be proved in a convenient decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 145000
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

variable (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)

/-- Finiteness of the occurrence set used in the construction of the rigid structure. -/
@[instance_reducible] def finiteOccurrences : Fintype (Classical.choice (atomic cylinders X)).occurrences :=
  letI := (finiteDimensional_iff cylinders (Classical.choice (atomic cylinders X))).mp hx
  Fintype.ofFinite _

/-- coev_X : ∅ → X ⊔ X̄ for finite-dimensional X. -/
def finiteCoev : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ barObject symmetricLaws unitorLaws X :=
  let d := Classical.choice (atomic cylinders X)
  letI := (finiteDimensional_iff cylinders d).mp hx
  letI := Fintype.ofFinite d.occurrences
  d.resolvedCoev symmetricLaws unitorLaws

/-- ev_X† : ∅ → X̄ ⊔ X for finite-dimensional X. -/
def finiteEvAdjoint : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws
    X ⊠ X :=
  let d := Classical.choice (atomic cylinders X)
  letI := (finiteDimensional_iff cylinders d).mp hx
  letI := Fintype.ofFinite d.occurrences
  d.resolvedEvAdjoint symmetricLaws unitorLaws twistLaws

theorem finiteCoev_eq (d : SectorResolution X) [Fintype d.occurrences] :
    finiteCoev symmetricLaws unitorLaws hx = d.resolvedCoev symmetricLaws unitorLaws := by
  let _ := finiteOccurrences hx
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_independent symmetricLaws unitorLaws _ d

theorem finiteEvAdjoint_eq (d : SectorResolution X) [Fintype d.occurrences] :
    finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx = d.resolvedEvAdjoint symmetricLaws unitorLaws
      twistLaws := by
  let _ := finiteOccurrences hx
  unfold finiteEvAdjoint
  exact SectorResolution.resolvedEvAdjoint_independent symmetricLaws unitorLaws twistLaws _ d

theorem finiteCoev_slide (f : X ⟶ Y) :
    finiteCoev symmetricLaws unitorLaws hx ≫ (f ⊠ₘ 𝟙 _) =
      finiteCoev symmetricLaws unitorLaws hy ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger f)) := by
  let _ := finiteOccurrences hx
  let _ := finiteOccurrences hy
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_slide symmetricLaws unitorLaws _ _ f

theorem finiteEvAdjoint_slide (f : X ⟶ Y) :
    finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx ≫ (𝟙 _ ⊠ₘ f) =
      finiteEvAdjoint symmetricLaws unitorLaws twistLaws hy ≫ (barMap symmetricLaws unitorLaws
        (dagger f) ⊠ₘ 𝟙 _) := by
  let _ := finiteOccurrences hx
  let _ := finiteOccurrences hy
  unfold finiteEvAdjoint
  exact SectorResolution.resolvedEvAdjoint_slide symmetricLaws unitorLaws twistLaws _ _ f

theorem finiteCoev_balance (f : X ⟶ X) :
    finiteCoev symmetricLaws unitorLaws hx ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (finiteCoev symmetricLaws unitorLaws hx) =
      finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx ≫ (𝟙 _ ⊠ₘ f) ≫
        dagger (finiteEvAdjoint symmetricLaws unitorLaws twistLaws hx) := by
  let _ := finiteOccurrences hx
  unfold finiteCoev finiteEvAdjoint
  exact SectorResolution.resolvedCoev_balance symmetricLaws unitorLaws twistLaws _ f

open scoped EndOrder

theorem finiteCoev_trace {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    finiteCoev symmetricLaws unitorLaws hx ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (finiteCoev symmetricLaws unitorLaws hx) =
      ((positiveTrace cylinders f).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  let _ := finiteOccurrences hx
  unfold finiteCoev
  exact SectorResolution.resolvedCoev_trace symmetricLaws unitorLaws _ hf

end Wormholes.TracePairingData.CBU
