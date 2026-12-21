module

public import WStar.FullSubcategory
public import Wormholes.BUCompletion
public import Wormholes.BUFiniteDimensional
public import Wormholes.BUPresentation

/-!
# The inclusion of the finite part generates the completed category

The sectors in the atomic resolution have finite trace. Their
orthogonal inclusions present each object as a sum of objects in
the finite part. No choice of representatives is required.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBU WStar.FullSubcategory

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} (cylinders :
    bordisms.CylinderSemigroup)

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

/-- The induced preduals on the finite objects. -/
def finitePresentation (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :
    WStar.Presentation (CBUfd.{w} cylinders partitionFunction traceFolds) :=
  WStar.FullSubcategory.presentation (finiteObjects cylinders) presentation

theorem finite_normal :
    (finitePresentation.{w} cylinders partitionFunction traceFolds).Normal presentation (finiteObjects
      cylinders).ι :=
  WStar.FullSubcategory.normal (finiteObjects cylinders) presentation

attribute [local irreducible] CBU.instCategory

theorem SectorResolution.isOrthogonalSum {X : CBU.{w} bordisms partitionFunction traceFolds}
    (d : SectorResolution X) :
    WStar.IsOrthogonalSum (fun i : d.occurrences => i.val.inclusion) where
  isometry i := i.val.isometry
  orthogonal {i j} h := d.orthogonal i.property j.property (fun e => h (Subtype.ext e))
  hom_ext := d.hom_ext

/-- The size of the resolving family takes account of the boundary and
bordism universes, even for a completion with smaller sums. -/
theorem finite_generates :
    WStar.Generates.{max v r w} (finiteObjects.{w} (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) cylinders).ι := by
  intro X
  obtain ⟨d⟩ := atomic cylinders X
  exact ⟨{
    Index := d.occurrences
    label := fun i => ⟨ofProjector i.val.obj, (d.sector cylinders i).finiteDimensional cylinders⟩
    sum := X
    inclusion := fun i => i.val.inclusion
    hu := d.isOrthogonalSum
    isometry := 𝟙 X
    hr := by rw [TauCeti.dagger_id, Category.id_comp] }⟩

/-- With the sum universe large enough, this is a Cauchy complete category
generated at its own sum universe by the finite part. -/
theorem finite_completion :
    WStar.IsCauchyComplete.{max v r w} (CBU.{max v r w} bordisms partitionFunction traceFolds) ∧
    WStar.Generates.{max v r w} (finiteObjects.{max v r w} (partitionFunction := partitionFunction)
      (traceFolds := traceFolds) cylinders).ι :=
  ⟨isCauchyComplete, finite_generates cylinders⟩

end Wormholes.TracePairingData.CBU
