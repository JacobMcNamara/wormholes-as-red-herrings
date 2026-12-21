module

public import Wormholes.BUEvaluation
public import Wormholes.BUKetFunctor

/-!
# Naturality of evaluation for the composite of a sector bra and ket
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 1200000

def partFunctor (i : sectors.Index) : CBU.{max v r t} bordisms partitionFunction traceFolds ⥤ CBU.{max v r
    t} bordisms partitionFunction traceFolds :=
  sectorFunctor (sector_simple sectors cylinders i) ⋙ ketFunctor sectors cylinders i

theorem evaluation_natural (i : sectors.Index) (f : X ⟶ Y) :
    (partFunctor.{t} sectors cylinders i).map f ≫ evaluation.{t} sectors cylinders i Y =
      evaluation.{t} sectors cylinders i X ≫ f := by
  change ketMap sectors cylinders i (K := coeff.{t} sectors cylinders i X) (L := coeff.{t} sectors cylinders i Y)
    (sectorMap sectors cylinders i f) ≫ evaluation.{t} sectors cylinders i Y = _
  apply ket_ext sectors cylinders i
  intro x
  simp only [sectorMap_comp, ContinuousLinearMap.comp_apply, ketMap_apply, evaluation_apply.{t}]

end Wormholes.TracePairingData.CBU
