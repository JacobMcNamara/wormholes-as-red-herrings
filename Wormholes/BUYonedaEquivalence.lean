module

public import WStar.HilbertRepresentation
public import Wormholes.BUYonedaNormal
public import Wormholes.BUYonedaPresheaf
public import Wormholes.BUYonedaFull

/-!
# The unitary W*-Yoneda equivalence of the completed category

For a sum universe containing all sector representatives and target
spaces, the full subcategory of normal linear dagger Hilbert presheaves
is equivalent to the category of completed objects. Both comparison
isomorphisms are unitary, and both functors preserve the dagger.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

/-- The category of normal linear dagger presheaves on completed objects. -/
abbrev Presheaf (bordisms : TracePairingData.{u,v,q,r} reflection) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :=
  WStar.Hilbert.Presheaf.{max v r t} (presentation.{max v r t} (bordisms := bordisms) (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds))

/-- Bundle the overlap and its unitary representations. -/
def solution :
    WStar.Hilbert.Representation presentation (pairing.{max v r t} sectors cylinders) where
  against_normal := against_normal sectors cylinders
  test_normal := test_normal sectors cylinders
  fullyFaithful := fullyFaithful sectors cylinders
  obj F := representing.{t} sectors F.obj
  comparison F := (representable.{t} sectors cylinders F.obj (WStar.Hilbert.Presheaf.normal F)).choose
  unitary F := (representable.{t} sectors cylinders F.obj (WStar.Hilbert.Presheaf.normal F)).choose_spec

/-- The equivalence in §7.4 with the Hilbert presheaf category. -/
abbrev equivalence : CBU.{max v r t} bordisms partitionFunction traceFolds ≌ Presheaf.{t} bordisms
    partitionFunction traceFolds :=
  (solution.{t} sectors cylinders).equivalence

theorem unit_unitary (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (equivalence.{t} sectors cylinders).unitIso.inv.app X =
      dagger ((equivalence.{t} sectors cylinders).unitIso.hom.app X) :=
  (solution.{t} sectors cylinders).unit_unitary X

theorem counit_unitary (F : Presheaf.{t} bordisms partitionFunction traceFolds) :
    (equivalence.{t} sectors cylinders).counitIso.inv.app F =
      TauCeti.dagger ((equivalence.{t} sectors cylinders).counitIso.hom.app F) :=
  (solution.{t} sectors cylinders).counit_unitary F

end Overlap
end Wormholes.TracePairingData.CBU
