module

public import Wormholes.BUCentral
public import Wormholes.BUKetLift

/-!
# Evaluation in a sector

Choose the universe of Hilbert sums large enough for both the
spatial manifolds and the bordisms. It then contains the multiplicity
spaces. The range projection of the evaluation map is the central
projection of the sector.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 800000

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

variable (i : sectors.Index)

abbrev coeff (X : CBU.{max v r t} bordisms partitionFunction traceFolds) : HilbertObject.{max v r t} :=
  multiplicity (sector_simple sectors cylinders i) X

abbrev part (X : CBU.{max v r t} bordisms partitionFunction traceFolds) := ketObj sectors i
    (coeff.{t} sectors cylinders i X)

def evaluation (X : CBU.{max v r t} bordisms partitionFunction traceFolds) : part.{t} sectors cylinders i X ⟶
    X :=
  ketLift sectors cylinders i (K := coeff.{t} sectors cylinders i X) (X := X) (ContinuousLinearMap.id ℂ _)

theorem sectorMap_evaluation_ne (X : CBU.{max v r t} bordisms partitionFunction traceFolds) {j : sectors.Index}
    (h : j ≠ i) :
    sectorMap sectors cylinders j (evaluation.{t} sectors cylinders i X) = 0 :=
  by
    unfold evaluation ketLift
    exact sectorMap_singleBlock_ne sectors cylinders i _ h

theorem evaluation_apply (x : sectorHilbert sectors cylinders i X) :
    sectorMap sectors cylinders i (evaluation.{t} sectors cylinders i X) (ketEquiv sectors cylinders i
      (coeff.{t} sectors cylinders i X) x) = x := by
  rw [evaluation, ketLift_apply]
  rfl

theorem dagger_evaluation_apply (x : sectorHilbert sectors cylinders i X) :
    sectorMap sectors cylinders i (dagger (evaluation.{t} sectors cylinders i X)) x =
      ketEquiv sectors cylinders i (coeff.{t} sectors cylinders i X) x := by
  rw [sectorMap_dagger]
  apply ext_inner_left ℂ
  intro y
  obtain ⟨z,rfl⟩ := (ketEquiv sectors cylinders i (coeff.{t} sectors cylinders i X)).surjective y
  rw [ContinuousLinearMap.adjoint_inner_right, evaluation_apply.{t},
    LinearIsometryEquiv.inner_map_map]

set_option maxHeartbeats 1600000 in
theorem evaluation_isometry (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    evaluation.{t} sectors cylinders i X ≫ dagger (evaluation.{t} sectors cylinders i X) = 𝟙 _ := by
  apply sectorMap_ext_of_support sectors cylinders i (fun _ h => ket_other sectors cylinders
    (coeff.{t} sectors cylinders i X) h)
  rw [sectorMap_comp, sectorMap_id]
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (ketEquiv sectors cylinders i (coeff.{t} sectors cylinders i X)).surjective y
  exact (congrArg (sectorMap sectors cylinders i (dagger (evaluation.{t} sectors cylinders i X)))
    (evaluation_apply.{t} sectors cylinders i x)).trans (dagger_evaluation_apply.{t} sectors cylinders i x)

theorem evaluation_range (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    dagger (evaluation.{t} sectors cylinders i X) ≫ evaluation.{t} sectors cylinders i X =
      centralBlock sectors cylinders i X := by
  apply sectorMap_ext sectors cylinders
  intro j
  rw [sectorMap_comp]
  by_cases h : j = i
  · subst j
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, dagger_evaluation_apply.{t}, evaluation_apply.{t},
      sectorMap_centralBlock]
    rfl
  · rw [sectorMap_evaluation_ne.{t} sectors cylinders i X h, sectorMap_centralBlock_ne sectors cylinders i X h,
      ContinuousLinearMap.zero_comp]

theorem evaluation_orthogonal (X : CBU.{max v r t} bordisms partitionFunction traceFolds) (j : sectors.Index)
    (h : i ≠ j) :
    evaluation.{t} sectors cylinders i X ≫ dagger (evaluation.{t} sectors cylinders j X) = 0 := by
  apply sectorMap_ext_of_support sectors cylinders i (fun _ hj => ket_other sectors cylinders
    (coeff.{t} sectors cylinders i X) hj)
  rw [sectorMap_comp, sectorMap_dagger, sectorMap_evaluation_ne.{t} sectors cylinders j X h, map_zero,
    ContinuousLinearMap.zero_comp]
  exact ((sectorFunctor (sector_simple sectors cylinders i)).map_zero (part.{t} sectors cylinders i X)
    (part.{t} sectors cylinders j X)).symm

theorem evaluation_ext {f g : X ⟶ Y}
    (h : ∀ j, evaluation.{t} sectors cylinders j X ≫ f = evaluation.{t} sectors cylinders j X ≫ g) : f = g := by
  apply sectorMap_ext sectors cylinders
  intro j
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun (congrArg (sectorMap sectors cylinders j) (h j))
    (ketEquiv sectors cylinders j (coeff.{t} sectors cylinders j X) x)
  simpa only [sectorMap_comp, ContinuousLinearMap.comp_apply, evaluation_apply.{t}] using he

end Wormholes.TracePairingData.CBU
