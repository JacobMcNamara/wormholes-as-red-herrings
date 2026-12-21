module

public import WStar.HilbertPairing
public import Wormholes.BUYonedaLaws

/-!
# The W*-Yoneda functor on completed baby universes

The opposite category implements the conjugate first argument via the
dagger. Both variable actions are complex linear and preserve adjoints.
Postcomposition acts naturally on every test object.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

def pairing : WStar.Hilbert.Pairing.{max w v r} (CBU.{w} bordisms partitionFunction traceFolds) where
  obj := space sectors cylinders
  pre := pre sectors cylinders
  post := post sectors cylinders
  pre_id := pre_id sectors cylinders
  post_id := post_id sectors cylinders
  pre_comp := pre_comp sectors cylinders
  post_comp := post_comp sectors cylinders
  pre_add := pre_add sectors cylinders
  post_add := post_add sectors cylinders
  pre_smul := pre_smul sectors cylinders
  post_smul := post_smul sectors cylinders
  pre_dagger := pre_dagger sectors cylinders
  post_dagger := post_dagger sectors cylinders
  commute := commute sectors cylinders

/-- Overlap against the variable test object. -/
abbrev against (Y : CBU.{w} bordisms partitionFunction traceFolds) := (pairing sectors cylinders).against Y

/-- Overlap with one fixed test object. -/
abbrev test (X : CBU.{w} bordisms partitionFunction traceFolds) := (pairing sectors cylinders).test X

/-- The overlap transformation associated to a morphism. -/
abbrev transform (g : Y ⟶ Y') := (pairing sectors cylinders).transform g

/-- Yoneda with Hilbert overlap in place of the ordinary hom set. -/
abbrev yoneda := (pairing.{w} sectors cylinders).yoneda

theorem transform_dagger (g : Y ⟶ Y') :
    transform sectors cylinders (dagger g) = (transform sectors cylinders g).dagger :=
  (pairing sectors cylinders).transform_dagger g

end Overlap
end Wormholes.TracePairingData.CBU
