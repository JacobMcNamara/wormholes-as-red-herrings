module

public import Wormholes.GermTimeCoordinates

/-!
# The 𝓧-structure on the cylinder and its time translations

Fix coordinates on ℝ × B as in (3.21) and an 𝓧-structure invariant
under time translations. We use a sheaf of sets here. `Local.extension`
will show how to obtain this structure from a germ at {0} × B.

A translation taking one compact region into another gives a morphism
of the corresponding germs of spacetime. If the image is the entire
second region, translation by the opposite parameter gives the inverse.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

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

/-- An 𝓧-structure on the whole cylinder with time translation symmetry. -/
structure TranslationInvariantStructure (pullbacks : Pullbacks admissibility sheaves)
    (C : TimeCoordinates admissibility i B) where
  value : Sections (sheaves i) ⊤
  invariant : ∀ a : ℝ, pullbacks.pull (Patch.global (C.translation_adm a)) value = value

namespace TranslationInvariantStructure

variable (T : TranslationInvariantStructure pullbacks C)
  {s t : Set (Y i)} {hs : IsCompact s} {ht : IsCompact t}

def piece (hs : IsCompact s) : StructuredRegion pullbacks.action := pullbacks.block T.value hs

def translate (a : ℝ) (h : MapsTo (C.translation a) s t) : T.piece hs ⟶ T.piece ht :=
  pullbacks.onBlock T.value T.value (C.translation_adm a) (T.invariant a) h

def translationIso (a : ℝ) (e : C.translation a '' s = t) : T.piece hs ≅ T.piece ht where
  hom := T.translate a (image_subset_iff.mp e.subset)
  inv := T.translate (-a) (by
    rintro y hy
    rw [← e] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rwa [C.translation_translation, neg_add_cancel, C.translation_zero])
  hom_inv_id := by
    apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    refine Eventually.of_forall fun (y : Y i) => congrArg some ?_
    change C.translation (-a) (C.translation a y) = y
    rw [C.translation_translation, neg_add_cancel, C.translation_zero]
  inv_hom_id := by
    apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    refine Eventually.of_forall fun (y : Y i) => congrArg some ?_
    change C.translation a (C.translation (-a) y) = y
    rw [C.translation_translation, add_neg_cancel, C.translation_zero]

end TranslationInvariantStructure

end Wormholes.Spatial.Germ
