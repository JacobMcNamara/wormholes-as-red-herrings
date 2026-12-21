module

public import WStar.HilbertPresheafNorm
public import Wormholes.BUBlockNorm
public import Wormholes.BUYonedaFull

/-!
# The operator norm of a categorical overlap transformation

Simple tests detect the norm. This applies even if the sector index is
empty, in which case every morphism vanishes.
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

set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 60000

theorem detectsNorm : (pairing.{w} sectors cylinders).DetectsNorm := by
  intro A B f
  constructor
  · rintro _ ⟨X,rfl⟩
    exact norm_post_le sectors cylinders X f
  · intro r hr
    have h (X : CBU.{w} bordisms partitionFunction traceFolds) : ‖post sectors cylinders X f‖ ≤ r := hr ⟨X,rfl⟩
    apply norm_le_of_blocks sectors cylinders f ((norm_nonneg (post sectors cylinders A f)).trans (h A))
    intro i
    rw [← extract_transform]
    have e := extract_bound sectors cylinders (transform sectors cylinders f) i
    rw [component_transform] at e
    exact e.trans (h (sector sectors i))

/-- Yoneda is isometric for the uniform norm on its transformations. -/
theorem norm_transform (f : Y ⟶ Y') :
    sSup (Set.range (fun X => ‖component sectors cylinders (transform sectors cylinders f) X‖)) = ‖f‖ :=
  (detectsNorm sectors cylinders f).csSup_eq ⟨_,Y,rfl⟩

end Overlap
end Wormholes.TracePairingData.CBU
