module

public import Wormholes.BUAtomic
public import Wormholes.BUCompareSum

/-!
# A projection on a sum is a sum of one-boundary projection images

For the atomic category of Section 7 the two orders of completion give
the same objects up to unitary isomorphism. Use each occurrence of each
image of a minimal projector separately. No basis of the multiplicity is needed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds}

set_option maxHeartbeats 900000 in
theorem SectorResolution.sum_unitary (d : SectorResolution X) :
    ∃ e : sum (fun k : d.occurrences => ofProjector.{max v r t} k.val.obj) ≅ X,
      e.inv = dagger e.hom ∧
        ∀ i, ιSum (fun k : d.occurrences => ofProjector.{max v r t} k.val.obj) i ≫ e.hom =
          i.val.inclusion := by
  exact exists_sum_unitary (fun k : d.occurrences => ofProjector.{max v r t} k.val.obj)
    (fun k => k.val.inclusion) (fun k => k.val.isometry)
    (fun k l h => d.orthogonal k.property l.property (fun e => h (Subtype.ext e)))
    (fun _ _ h => d.hom_ext h)

theorem geometric_sum (cylinders : bordisms.CylinderSemigroup) (X : CBU.{max v r t} bordisms partitionFunction
    traceFolds) :
    ∃ (I : Type (max v r t)) (V : I → ProjectorImage bordisms partitionFunction traceFolds),
      (∀ i, (V i).IsMinimal) ∧
      ∃ e : sum (fun i => ofProjector.{max v r t} (V i)) ≅ X, e.inv = dagger e.hom := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e,he,_⟩ := SectorResolution.sum_unitary.{t} d
  exact ⟨d.occurrences,fun i => i.val.obj,fun i => i.val.minimal,e,he⟩

end Wormholes.TracePairingData.CBU
