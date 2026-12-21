module

public import Wormholes.BUEvaluation
public import Wormholes.BULiftSum

/-!
# The unitary direct sum of the sectors of an arbitrary object

The summands are the actual kets of the Hilbert spaces of morphisms
from the simple objects. Evaluation on all these summands gives a
unitary with the original object. The universe lift only reindexes the
same sectors in the universe in which the direct sum is formed.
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

set_option maxHeartbeats 1800000

variable (X : CBU.{max v r t} bordisms partitionFunction traceFolds)

/-- The family μ ↦ Hom(μ,X) ⊗ μ. -/
abbrev parts (i : sectors.Index) := part.{t} sectors cylinders i X

def expansion : CBU.{max v r t} bordisms partitionFunction traceFolds := liftedSum.{t}
    (parts.{t} sectors cylinders X)

def sectorInclusion (i : sectors.Index) : part.{t} sectors cylinders i X ⟶ expansion.{t} sectors cylinders X :=
  liftedSumIn.{t} (parts.{t} sectors cylinders X) i

theorem exists_resolution :
    ∃ e : expansion.{t} sectors cylinders X ≅ X, e.inv = dagger e.hom ∧
      ∀ i, sectorInclusion.{t} sectors cylinders X i ≫ e.hom = evaluation.{t} sectors cylinders i X :=
  exists_liftedSum_unitary.{t} (parts.{t} sectors cylinders X) (fun i => evaluation.{t} sectors cylinders i X)
    (fun i => evaluation_isometry.{t} sectors cylinders i X)
    (fun i j => evaluation_orthogonal.{t} sectors cylinders i X j)
    (fun _ _ h => evaluation_ext.{t} sectors cylinders h)

def resolution : expansion.{t} sectors cylinders X ≅ X :=
  (exists_resolution.{t} sectors cylinders X).choose

theorem resolution_unitary :
    (resolution.{t} sectors cylinders X).inv = dagger (resolution.{t} sectors cylinders X).hom :=
  (exists_resolution.{t} sectors cylinders X).choose_spec.1

theorem resolution_inclusion (i : sectors.Index) :
    sectorInclusion.{t} sectors cylinders X i ≫ (resolution.{t} sectors cylinders X).hom =
      evaluation.{t} sectors cylinders i X :=
  (exists_resolution.{t} sectors cylinders X).choose_spec.2 i

theorem expansion_ext {f g : expansion.{t} sectors cylinders X ⟶ Y}
    (h : ∀ i, sectorInclusion.{t} sectors cylinders X i ≫ f = sectorInclusion.{t} sectors cylinders X i ≫
      g) : f = g :=
  liftedSum_ext.{t} (parts.{t} sectors cylinders X) h

theorem resolution_unique (e : expansion.{t} sectors cylinders X ≅ X)
    (h : ∀ i, sectorInclusion.{t} sectors cylinders X i ≫ e.hom = evaluation.{t} sectors cylinders i X) :
    e = resolution.{t} sectors cylinders X :=
  Iso.ext (expansion_ext.{t} sectors cylinders X (fun i => (h i).trans (resolution_inclusion.{t} sectors
    cylinders X i).symm))

end Wormholes.TracePairingData.CBU
