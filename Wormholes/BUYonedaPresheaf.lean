module

public import Wormholes.BUYonedaRepresent
public import Wormholes.BUYonedaRealize

/-!
# Representability of normal linear dagger Hilbert presheaves

Use a completion universe containing the sector representatives and
the target Hilbert spaces. No separability or finite-multiplicity
condition is imposed.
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

variable (F : (CBU.{max v r t} bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max v r t} ℂ)

/-- The prescribed multiplicities are the values of the presheaf at the simples. -/
def multiplicities (i : sectors.Index) : HilbertObject.{max v r t} :=
  ⟨F.obj (Opposite.op (sector sectors i))⟩

/-- A representing object, constructed by summing the principal sector kets. -/
def representing : CBU.{max v r t} bordisms partitionFunction traceFolds :=
  sectorSum.{t} sectors (multiplicities.{t} sectors F)

def representingBlock (i : sectors.Index) :
    sectorHilbert sectors cylinders i (representing.{t} sectors F) ≃ₗᵢ[ℂ] F.obj (Opposite.op
      (sector sectors i)) :=
  (sectorSum.multiplicity.{t} sectors cylinders (multiplicities.{t} sectors F) i).symm

variable [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

theorem representable (n : presentation.opposite.Normal WStar.Hilbert.presentation F) :
    ∃ e : against sectors cylinders (representing.{t} sectors F) ≅ F, e.inv = e.hom.dagger :=
  representable_of_blocks sectors cylinders F n (representingBlock.{t} sectors cylinders F)

end Overlap
end Wormholes.TracePairingData.CBU
