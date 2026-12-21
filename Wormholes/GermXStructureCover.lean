module

public import Wormholes.GermRegionCover
public import Wormholes.GermXStructure
public import Wormholes.SpatialComponentMaps
public import Wormholes.SpatialBoundaryInduction

/-!
# Equality of germs on a common boundary

Suppose the images of the component maps cover the common boundary.
Two germs agreeing after composition with each component map agree
on the whole boundary, provided the admissible maps send neighborhoods
to neighborhoods. Local diffeomorphisms have this property. The
empty family covers the empty boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open Filter
open scoped Topology

open CategoryTheory Outward Outward.ComponentMaps

universe v u w j
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {action : Action admissibility sheaves}
  {L : Type*} [Groupoid L] {Φ : L ⥤ StructuredRegion action} {A : Boundary.{j} L}
  {M Z : StructuredRegion action}

def Covers (a : ComponentMaps Φ A M) : Prop :=
  ∀ x : M.region.carrier, ∃ j : A.Index, ∃ y, Region.point (a j).val y = x

theorem Covers.detects {a : ComponentMaps Φ A M} (ha : Covers a) (h : admissibility.LocallyOpen)
    {m n : M ⟶ Z} (e : post Φ a m = post Φ a n) : m = n := by
  apply hom_ext
  apply Region.joint_of_cover h (U := fun j => (Φ.obj (A.piece j)).region)
    (fun j => (a j).val) ha
  intro j
  exact congrArg Subtype.val (congrFun e j)

theorem Covers.iso {a : ComponentMaps Φ A M} (ha : Covers a) (k : M ≅ Z) :
    Covers (post Φ a k.hom) := by
  intro x
  obtain ⟨j,y,e⟩ := ha (Region.point k.inv.val x)
  refine ⟨j,y,?_⟩
  change Region.point ((a j).val ≫ k.hom.val) y = _
  rw [Region.point_comp,e,← Region.point_comp, ← comp_val, k.inv_hom_id,
    id_val,Region.point_id]

theorem covers_singleton (l : L) (k : Φ.obj l ≅ M) :
    Covers (Φ := Φ) (A := Boundary.singleton.{j} l) (fun _ => k.hom) := by
  intro x
  refine ⟨PUnit.unit,Region.point k.inv.val x,?_⟩
  change Region.point k.hom.val (Region.point k.inv.val x) = _
  rw [← Region.point_comp,← comp_val,k.inv_hom_id,id_val,Region.point_id]

end Wormholes.Spatial.Germ.StructuredRegion
