module

public import Wormholes.GermSpacetime
public import Wormholes.GermRegionEmpty
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The two regions in a disjoint union of ambient manifolds

Each inclusion gives an isomorphism onto its image. Only for a
nonempty region do we need to extend the inverse by a retraction
of the ambient inclusion.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter Set CategoryTheory
open scoped Topology Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

def sum (X Y : Spacetime.{u} smoothModel) : Spacetime.{u} smoothModel where
  space := X.space ⊕ Y.space

variable {A : Region (rule.{u} smoothModel)} {Y : Spacetime.{u} smoothModel}

theorem exists_image_iso (f : A.index.space → Y.space) (hf : ContMDiff smoothModel smoothModel ∞ f)
    (ho : IsOpen (range f))
    (hr : ∀ _ : A.index.space, ∃ g : Y.space → A.index.space,
      Function.LeftInverse g f ∧ ContMDiff smoothModel smoothModel ∞ g) :
    ∃ h : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt smoothModel smoothModel ∞ f y,
      IsIso (Region.map (A := A)
        (B := Region.piece (rule smoothModel) (i := Y) (f '' A.carrier) (A.compact.image hf.continuous))
        f (mapsTo_image f A.carrier) h) := by
  let B := Region.piece (rule smoothModel) (i := Y) (f '' A.carrier) (A.compact.image hf.continuous)
  rcases A.carrier.eq_empty_or_nonempty with hem | ⟨x, _⟩
  · have hB : B.carrier = ∅ := by
      change f '' A.carrier = ∅
      rw [hem, image_empty]
    refine ⟨fun _ hx => False.elim (notMem_empty _ (hem ▸ hx)), ?_⟩
    exact ⟨Region.fromEmpty B hB A, (Region.initial A hem A).2.elim _ _,
      (Region.initial B hB B).2.elim _ _⟩
  obtain ⟨g, hg, hg'⟩ := hr x
  let e : OpenPartialHomeomorph A.index.space Y.space := {
    toFun := f
    invFun := g
    source := univ
    target := range f
    map_source' := fun x _ => mem_range_self x
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => hg x
    right_inv' := by rintro _ ⟨x, rfl⟩; exact congrArg f (hg x)
    open_source := isOpen_univ
    open_target := ho
    continuousOn_toFun := hf.continuous.continuousOn
    continuousOn_invFun := hg'.continuous.continuousOn }
  let p : Map A.carrier B.carrier := {
    partialHomeomorph := e
    source := subset_univ _
    target := image_subset_range _ _
    maps := mapsTo_image f A.carrier
    back := by rintro _ ⟨x, hx, rfl⟩; change g (f x) ∈ A.carrier; rwa [hg x] }
  have hp : p.Smooth smoothModel smoothModel :=
    ⟨fun _ _ => Eventually.of_forall hf, fun _ _ => Eventually.of_forall hg'⟩
  exact ⟨hp.etale_forward, (Region.ofEtale (A := A) (B := B) p hp).isIso_hom⟩

def imageIso (f : A.index.space → Y.space) (hf : ContMDiff smoothModel smoothModel ∞ f)
    (ho : IsOpen (range f))
    (hr : ∀ _ : A.index.space, ∃ g : Y.space → A.index.space,
      Function.LeftInverse g f ∧ ContMDiff smoothModel smoothModel ∞ g) :
    A ≅ Region.piece (rule smoothModel) (i := Y) (f '' A.carrier) (A.compact.image hf.continuous) := by
  let q := exists_image_iso (A := A) (Y := Y) f hf ho hr
  letI := q.choose_spec
  exact asIso (Region.map f (mapsTo_image f A.carrier) q.choose)

def sumLeft (A : Region (rule.{u} smoothModel)) (Y : Spacetime.{u} smoothModel) :
    A ≅ Region.piece (rule smoothModel) (i := sum A.index Y)
      (Sum.inl '' A.carrier) (A.compact.image continuous_inl) :=
  imageIso (Y := sum A.index Y) Sum.inl ContMDiff.inl isOpen_range_inl
    (fun x => ⟨Sum.elim id (fun _ => x), fun _ => rfl, contMDiff_id.sumElim contMDiff_const⟩)

def sumRight (X : Spacetime.{u} smoothModel) (B : Region (rule.{u} smoothModel)) :
    B ≅ Region.piece (rule smoothModel) (i := sum X B.index)
      (Sum.inr '' B.carrier) (B.compact.image continuous_inr) :=
  imageIso (Y := sum X B.index) Sum.inr ContMDiff.inr isOpen_range_inr
    (fun x => ⟨Sum.elim (fun _ => x) id, fun _ => rfl, contMDiff_const.sumElim contMDiff_id⟩)

end Wormholes.Spatial.Germ.Spacetime
