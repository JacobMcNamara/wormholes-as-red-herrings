module

public import Wormholes.GermCylinderRemovedRegion
public import Wormholes.GermCylinderGluingPushout

/-!
# Gluing C_B(β) to M_cut

The pushout along the slice at τ = −β recovers M. Here the cylinder
is equipped with the given 𝓧-structure and its boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {C : TimeCoordinates admissibility i B}
  {j : D} {K L : Set (Y j)} {hK : IsCompact K} {x : SectionGerm.Rep (sheaves j) K}
  {e : OpenPartialHomeomorph (ℝ × B) (Y j)} {T : TranslationInvariantStructure pullbacks C} [CompactSpace B]
  {p : T.Collar x e} {a r : ℝ} (q : p.Short hK a r)


theorem pushout [T2Space (Y j)] :
    IsPushout q.intoCore (T.start q.cut.hr) q.cut.left q.intoBody := by
  refine q.cut.pushout.of_iso q.cutSliceIso.symm (Iso.refl _) q.bandIso.symm
    (Iso.refl _) ?_ ?_ ?_ ?_
  · change q.cut.first ≫ 𝟙 _ = q.cutSliceIso.inv ≫ q.cutSliceIso.hom ≫ q.cut.first
    rw [Category.comp_id, Iso.inv_hom_id_assoc]
  · change q.cut.second ≫ q.bandIso.inv = q.cutSliceIso.inv ≫ T.start q.cut.hr
    apply (cancel_mono q.bandIso.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      q.start_bandIso, Iso.inv_hom_id_assoc]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change q.cut.right ≫ 𝟙 _ = q.bandIso.inv ≫ q.bandIso.hom ≫ q.cut.right
    rw [Category.comp_id, Iso.inv_hom_id_assoc]

end Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short
