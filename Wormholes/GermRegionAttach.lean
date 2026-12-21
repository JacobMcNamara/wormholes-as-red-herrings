module

public import Wormholes.GermRegionFacingCover
public import Wormholes.GermRegionImage
public import Wormholes.GermRegionBijective
public import Wormholes.GermRegionEtale

/-!
# Identification of the two images of the common boundary

An interface embedded on both sides gives a smooth identification
between the two compact images. Testing sides in the original interface
is enough to establish the overlap and filling conditions in the two
ambient manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set
open scoped Manifold ContDiff
universe u v w
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
    [TopologicalSpace ModelSpace]
  {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} [∀ i, ChartedSpace ModelSpace (X i)]
  {A B C D : Region (Rule.etale smoothModel X)}


variable (f : D ⟶ A) (g : D ⟶ B)

def rangeIso [T2Space (X A.index)] (hf : Function.Injective (point f)) :
    D ≅ piece (Rule.etale smoothModel X) (image f) (image_compact f) := by
  let _ : T2Space (X (piece (Rule.etale smoothModel X) (image f) (image_compact f)).index) :=
    inferInstanceAs (T2Space (X A.index))
  let _ := iso_of_bijective (toImage f) (toImage_bijective f hf)
  exact asIso (toImage f)

theorem rangeIso_incl [T2Space (X A.index)] (hf : Function.Injective (point f)) :
    (rangeIso f hf).hom ≫ incl (ht := A.compact) (image_subset f) = f :=
  toImage_incl f

theorem image_nonempty (hne : D.carrier.Nonempty) : (image f).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨_,⟨x,hx⟩,rfl⟩

variable [T2Space (X A.index)] [T2Space (X B.index)]

theorem attach (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (hne : D.carrier.Nonempty) :
    ∃ p : Map (image f) (image g), ∃ hp : p.Smooth smoothModel smoothModel,
      (rangeIso f hf).hom ≫
        (ofEtale (A := piece (Rule.etale smoothModel X) (image f) (image_compact f))
          (B := piece (Rule.etale smoothModel X) (image g) (image_compact g)) p hp).hom =
      (rangeIso g hg).hom := by
  obtain ⟨p,hp,he,_⟩ := etale_present_iso ((rangeIso f hf).symm ≪≫ rangeIso g hg)
    (image_nonempty f hne)
  refine ⟨p,hp,?_⟩
  exact (congrArg (fun z => (rangeIso f hf).hom ≫ z) he).trans
    ((rangeIso f hf).hom_inv_id_assoc (rangeIso g hg).hom)

theorem facing_images (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (h : Facing f g) (p : Map (image f) (image g)) (hp : p.Smooth smoothModel smoothModel)
    (he : (rangeIso f hf).hom ≫
        (ofEtale (A := piece (Rule.etale smoothModel X) (image f) (image_compact f))
          (B := piece (Rule.etale smoothModel X) (image g) (image_compact g)) p hp).hom =
      (rangeIso g hg).hom) :
    ∀ᶠ x in 𝓝ˢ (image f), (x ∈ A.carrier ∨ p.partialHomeomorph x ∈ B.carrier) ∧
      (x ∈ A.carrier → p.partialHomeomorph x ∈ B.carrier → x ∈ image f) := by
  let l := incl (admissibility := Rule.etale smoothModel X) (hs := image_compact f) (ht := A.compact)
    (image_subset f)
  let r := incl (admissibility := Rule.etale smoothModel X) (hs := image_compact g) (ht := B.compact)
    (image_subset g)
  let k := ofEtale (A := piece (Rule.etale smoothModel X) (image f) (image_compact f))
    (B := piece (Rule.etale smoothModel X) (image g) (image_compact g)) p hp
  have hs : Facing l (k.hom ≫ r) := by
    apply facing_of_iso (Rule.etale_open smoothModel X) (rangeIso f hf)
    rw [← Category.assoc,show (rangeIso f hf).hom ≫ k.hom = _ from he]
    exact (show Facing ((rangeIso f hf).hom ≫ l) ((rangeIso g hg).hom ≫ r) by
      unfold l r
      rw [rangeIso_incl,rangeIso_incl]
      exact h)
  have h' := hs _ _ rfl rfl
  filter_upwards [h'] with x hx
  let P := ∃ y ∈ A.carrier, some x = some y
  let Q := ∃ y ∈ B.carrier, some (p.partialHomeomorph x) = some y
  change (P ∨ Q) ∧ (P → Q → x ∈ image f) at hx
  have eP : P ↔ x ∈ A.carrier := by simp [P]
  have eQ : Q ↔ p.partialHomeomorph x ∈ B.carrier := by simp [Q]
  rwa [eP,eQ] at hx

end Wormholes.Spatial.Germ.Region
