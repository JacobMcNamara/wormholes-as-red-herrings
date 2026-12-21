module

public import Wormholes.GermXStructurePiece
public import Wormholes.GermRegionImage

/-!
# Factoring an 𝓧-preserving map through a compact subregion

If the image is contained in the subregion, restrict the target
𝓧-structure by pullback. This preserves the equality of the 𝓧-structures and
the germ of the ambient map.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open CategoryTheory Set

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}

/-- The given compact subset with the restricted 𝓧-structure. -/
def portion (A : StructuredRegion action) {s : Set (X A.region.index)} (hs : IsCompact s)
    (h : s ⊆ A.region.carrier) : StructuredRegion action :=
  piece action hs (SectionGerm.restrict A.xStructure h)

/-- Include the restricted region in the original one. -/
def admitPart (A : StructuredRegion action) {s : Set (X A.region.index)} (hs : IsCompact s)
    (h : s ⊆ A.region.carrier) : portion A hs h ⟶ A :=
  incl (hs := hs) (ht := A.region.compact) (y := A.xStructure) h rfl

variable {A D : StructuredRegion action} {s : Set (X A.region.index)}

theorem factor_part (f : D ⟶ A) (hs : IsCompact s) (h : s ⊆ A.region.carrier)
    (hf : Region.image f.val ⊆ s) :
    ∃ g : D ⟶ portion A hs h, g ≫ admitPart A hs h = f := by
  let g : D.region ⟶ (portion A hs h).region :=
    Region.toImage f.val ≫ Region.incl (ht := hs) hf
  have eg : g ≫ (admitPart A hs h).val = f.val := by
    change (Region.toImage f.val ≫ Region.incl (ht := hs) hf) ≫
      Region.incl (ht := A.region.compact) h = f.val
    rw [Category.assoc, Region.incl_comp]
    exact Region.toImage_incl f.val
  have hg : action.pull g (portion A hs h).xStructure = D.xStructure := by
    rw [← (admitPart A hs h).property, ← action.comp, eg, f.property]
  exact ⟨⟨g, hg⟩, hom_ext eg⟩

variable {hs : IsCompact s} {h : s ⊆ A.region.carrier} {f : D ⟶ A} {g : D ⟶ portion A hs h}

theorem point_factor_part (e : g ≫ admitPart A hs h = f) (x : D.region.carrier) :
    (Region.point g.val x).val = (Region.point f.val x).val := by
  rw [← e, comp_val, Region.point_comp]
  exact (Region.point_incl (admissibility := admissibility) (hs := hs) (ht := A.region.compact) h
    (Region.point g.val x)).symm

theorem image_factor_part (e : g ≫ admitPart A hs h = f) :
    Region.image g.val = Region.image f.val :=
  congrArg Set.range (funext (point_factor_part e))

theorem injective_factor_part (e : g ≫ admitPart A hs h = f)
    (hi : Function.Injective (Region.point f.val)) : Function.Injective (Region.point g.val) := by
  intro x y he
  apply hi
  apply Subtype.ext
  exact (point_factor_part e x).symm.trans ((congrArg Subtype.val he).trans (point_factor_part e y))

end Wormholes.Spatial.Germ.StructuredRegion
