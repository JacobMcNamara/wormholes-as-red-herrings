module

public import Wormholes.GermTranslationInvariantStructure

/-!
# Invariance under translations within an open set

A section on an open set is invariant when every translation from an
open subset back into that set pulls it back to its restriction. The
two endpoints must lie in the open set. There is no hypothesis on the
intervening times.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter Set TopologicalSpace Cylinder SectionGerm

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {U V W : Opens (Y i)}

namespace TimeCoordinates

theorem translationPatch (C : TimeCoordinates admissibility i B) (a : ℝ) (ha : MapsTo (C.translation a) W U) :
    Patch admissibility W U (some ∘ C.translation a) :=
  fun y hy => ⟨C.translation a, EventuallyEq.rfl, ha hy, C.translation_adm a y⟩

/-- On every open subset W of U whose translate lies in U, the pullback
by the time translation agrees with restriction to W. -/
def InvariantOn (pullbacks : Pullbacks admissibility sheaves) (C : TimeCoordinates admissibility i B)
    (x : Sections (sheaves i) U) :
    Prop :=
  ∀ {W : Opens (Y i)} (h : W ≤ U) (a : ℝ) (ha : MapsTo (C.translation a) W U),
    pullbacks.pull (C.translationPatch a ha) x = res (sheaves i) h x

variable (C : TimeCoordinates admissibility i B)

def translated (U : Opens (Y i)) (a : ℝ) : Opens (Y i) :=
  ⟨C.translation a ⁻¹' (U : Set (Y i)), U.isOpen.preimage (C.continuous_translation a)⟩

theorem mapsTo_of_translated (U : Opens (Y i)) (a : ℝ) :
    MapsTo (C.translation a) (C.translated U a) U :=
  fun _ hy => hy

theorem translated_cover (hU : C.chart ⁻¹' zero B ⊆ U) (y : Y i) :
    ∃ a, y ∈ C.translated U a := by
  refine ⟨-(C.chart y).1, hU ?_⟩
  change (C.chart (C.translation (-(C.chart y).1) y)).1 = 0
  simp [timeTranslation]

theorem pull_translation_global (pullbacks : Pullbacks admissibility sheaves) (a : ℝ)
    (ha : MapsTo (C.translation a) W U)
    (z : Sections (sheaves i) ⊤) :
    res (sheaves i) (show W ≤ ⊤ from le_top) (pullbacks.pull (Patch.global (C.translation_adm a)) z) =
      pullbacks.pull (C.translationPatch a ha) (res (sheaves i) le_top z) :=
  (pullbacks.shrink (Patch.global (C.translation_adm a)) le_top z).trans
    (pullbacks.enlarge (C.translationPatch a ha) le_top z)

theorem pull_translation_sub (pullbacks : Pullbacks admissibility sheaves) (a b : ℝ)
    (ha : MapsTo (C.translation a) W V)
    (hd : MapsTo (C.translation (b-a)) V U) (hb : MapsTo (C.translation b) W U)
    (x : Sections (sheaves i) U) :
    pullbacks.pull (C.translationPatch a ha) (pullbacks.pull (C.translationPatch (b-a) hd) x) =
      pullbacks.pull (C.translationPatch b hb) x := by
  rw [← pullbacks.comp]
  apply pullbacks.congr
  intro y _
  change some (C.translation (b-a) (C.translation a y)) = some (C.translation b y)
  rw [C.translation_translation, sub_add_cancel]

/-- Whenever two translations take an open set into the original domain,
they give the same pullback of an invariant section. -/
theorem pull_compare (pullbacks : Pullbacks admissibility sheaves) (a b : ℝ) (ha : MapsTo (C.translation a) W U)
    (hb : MapsTo (C.translation b) W U) (x : Sections (sheaves i) U) (hx : InvariantOn pullbacks C x) :
    pullbacks.pull (C.translationPatch a ha) x = pullbacks.pull (C.translationPatch b hb) x := by
  let V := U ⊓ C.translated U (b-a)
  have hv : V ≤ U := inf_le_left
  have hk : MapsTo (C.translation a) W V := by
    intro y hy
    refine ⟨ha hy, ?_⟩
    change C.translation (b-a) (C.translation a y) ∈ U
    rw [C.translation_translation, sub_add_cancel]
    exact hb hy
  have hd : MapsTo (C.translation (b-a)) V U := fun _ hy => hy.2
  refine (pullbacks.enlarge (C.translationPatch a hk) hv x).trans ?_
  rw [← hx hv (b-a) hd]
  exact C.pull_translation_sub pullbacks a b hk hd hb x

end TimeCoordinates

variable {C : TimeCoordinates admissibility i B}

theorem TranslationInvariantStructure.restrict_translation (T : TranslationInvariantStructure pullbacks C)
    (a : ℝ) (ha : MapsTo (C.translation a) W U) :
    res (sheaves i) (show W ≤ ⊤ from le_top) T.value =
      pullbacks.pull (C.translationPatch a ha) (res (sheaves i) le_top T.value) := by
  rw [← C.pull_translation_global pullbacks a ha, T.invariant]

theorem TranslationInvariantStructure.invariantOn (T : TranslationInvariantStructure pullbacks C)
    (U : Opens (Y i)) :
    TimeCoordinates.InvariantOn pullbacks C (res (sheaves i) (show U ≤ ⊤ from le_top) T.value) := by
  intro W h a ha
  rw [← T.restrict_translation a ha, res_res]

end Wormholes.Spatial.Germ
