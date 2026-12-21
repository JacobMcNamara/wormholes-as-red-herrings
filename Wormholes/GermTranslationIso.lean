module

public import Wormholes.GermRegionInclusion
public import Wormholes.GermRuleSmooth
public import Wormholes.GermTimeTranslation
public import Mathlib.CategoryTheory.Iso

/-!
# Translation as an isomorphism of smooth regions

The smooth rule on the ambient product admits all translations of the time
coordinate. They compose by addition and restrict along compact subsets
without changing their ambient representatives.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open CategoryTheory Filter Set
open scoped Manifold Topology

universe v u

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (X : D → Type u)
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)]

/-- Smooth local maps of products with a real time coordinate. -/
def Rule.productSmooth : Rule (fun i => ℝ × X i) :=
  Rule.smooth ((𝓘(ℝ, ℝ)).prod smoothModel) (fun i => ℝ × X i)

namespace Region

open Cylinder

variable {i : D} {s t u v : Set (ℝ × X i)}
  {hs : IsCompact s} {ht : IsCompact t} {hu : IsCompact u} {hv : IsCompact v}

section Images

omit [∀ i, TopologicalSpace (X i)]

theorem translation_zero_image (s : Set (ℝ × X i)) : timeTranslation (X i) 0 '' s = s := by
  have h : timeTranslation (X i) 0 = id := by
    funext x
    simp [timeTranslation]
  rw [h, image_id]

theorem translation_comp_image (a b : ℝ) (e : timeTranslation (X i) a '' s = t)
    (f : timeTranslation (X i) b '' t = u) : timeTranslation (X i) (b + a) '' s = u := by
  have h : timeTranslation (X i) (b + a) = timeTranslation (X i) b ∘ timeTranslation (X i) a := by
    funext x
    simp [timeTranslation, add_assoc]
  rw [h, ← f, ← e, image_image]
  rfl

theorem translation_subset (a : ℝ) (e : timeTranslation (X i) a '' s = t)
    (f : timeTranslation (X i) a '' u = v) (h : s ⊆ u) : t ⊆ v := by
  rw [← e, ← f]
  exact image_mono h

theorem translation_inv_image (a : ℝ) (e : timeTranslation (X i) a '' s = t) :
    timeTranslation (X i) (-a) '' t = s := by
  rw [← e, image_image]
  exact (congrArg (fun f => f '' s) (show timeTranslation (X i) (-a) ∘ timeTranslation (X i) a = id from
    funext (timeTranslation_left_inv (X i) a))).trans (image_id s)

end Images

local notation "PS" => Rule.productSmooth smoothModel X

/-- The two smooth translations give inverse arrows on the indicated pieces. -/
def translationIso (a : ℝ) (he : timeTranslation (X i) a '' s = t) :
    piece PS s hs ≅ piece PS t ht where
  hom := map (timeTranslation (X i) a) (image_subset_iff.mp he.subset) fun _ _ =>
    Eventually.of_forall (timeTranslation_contMDiffAt smoothModel (X i) a)
  inv := map (timeTranslation (X i) (-a)) (image_subset_iff.mp (translation_inv_image X a he).subset)
    fun _ _ => Eventually.of_forall (timeTranslation_contMDiffAt smoothModel (X i) (-a))
  hom_inv_id := by
    apply mk_eq.mpr
    intro x _
    exact Eventually.of_forall fun y => congrArg some (timeTranslation_left_inv (X i) a y)
  inv_hom_id := by
    apply mk_eq.mpr
    intro x _
    exact Eventually.of_forall fun y => congrArg some (timeTranslation_right_inv (X i) a y)

theorem translation_comp (a b : ℝ) (e : timeTranslation (X i) a '' s = t)
    (f : timeTranslation (X i) b '' t = u) (g : timeTranslation (X i) (b + a) '' s = u) :
    (translationIso smoothModel X a (hs := hs) (ht := ht) e).hom ≫ (translationIso smoothModel X b (ht :=
      hu) f).hom =
      (translationIso smoothModel X (b + a) g).hom := by
  apply mk_eq.mpr
  intro x _
  refine Eventually.of_forall fun y => congrArg some ?_
  change timeTranslation (X i) b (timeTranslation (X i) a y) = timeTranslation (X i) (b + a) y
  simp [timeTranslation, add_assoc]

theorem translation_zero (e : timeTranslation (X i) 0 '' s = s) :
    (translationIso smoothModel X 0 (hs := hs) (ht := hs) e).hom = 𝟙 (piece PS s hs) := by
  apply mk_eq.mpr
  intro x _
  refine Eventually.of_forall fun y => congrArg some ?_
  change timeTranslation (X i) 0 y = y
  exact Prod.ext (zero_add _) rfl

theorem translation_natural (a : ℝ) (e : timeTranslation (X i) a '' s = t)
    (f : timeTranslation (X i) a '' u = v) (h : s ⊆ u) (k : t ⊆ v) :
    incl (admissibility := PS) (hs := hs) h ≫ (translationIso smoothModel X a (hs := hu) (ht := hv) f).hom =
      (translationIso smoothModel X a (ht := ht) e).hom ≫ incl (admissibility := PS) k := by
  apply mk_eq.mpr
  intro x _
  exact EventuallyEq.rfl

theorem translation_comp_iso (a b : ℝ) (e : timeTranslation (X i) a '' s = t)
    (f : timeTranslation (X i) b '' t = u) (g : timeTranslation (X i) (b + a) '' s = u) :
    translationIso smoothModel X a (hs := hs) (ht := ht) e ≪≫ translationIso smoothModel X b (ht := hu) f =
      translationIso smoothModel X (b + a) g :=
  Iso.ext (translation_comp smoothModel X a b e f g)

theorem translation_zero_iso (e : timeTranslation (X i) 0 '' s = s) :
    translationIso smoothModel X 0 (hs := hs) (ht := hs) e = Iso.refl (piece PS s hs) :=
  Iso.ext (translation_zero smoothModel X e)

theorem translation_symm (a : ℝ) (e : timeTranslation (X i) a '' s = t) :
    (translationIso smoothModel X a (hs := hs) (ht := ht) e).symm =
      translationIso smoothModel X (-a) (translation_inv_image X a e) :=
  Iso.ext rfl

end Region

end Wormholes.Spatial.Germ
