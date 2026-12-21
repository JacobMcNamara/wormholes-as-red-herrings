module

public import Wormholes.GermGluingChart
public import Wormholes.GermRegionEtale
public import Wormholes.GermTransportGlue

/-!
# Gluing compact regions with 𝓧-structure in a common ambient manifold

The images of the two compact regions cover their union and
intersect along the image of the common boundary. The transition
map agrees near the gluing locus with the specified map of germs.
Use this to compare the restrictions of the 𝓧-structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.GluingChart

open Filter CategoryTheory Set
open scoped Topology Manifold ContDiff

universe v u w

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {X : D → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)]
  {i j k : D} {K S : Set (X i)} {L T : Set (X j)} {p : Map S T}

local notation "localDiffeomorphismRule" => Rule.etale smoothModel X

/-- A smooth chart identifies a compact region with its image. -/
def imageIso (f : OpenPartialHomeomorph (X i) (X k)) (h : K ⊆ f.source)
    (hK : IsCompact K) (hf : ContMDiffOn smoothModel smoothModel ∞ f f.source)
    (hi : ContMDiffOn smoothModel smoothModel ∞ f.symm f.target) :
    Region.piece localDiffeomorphismRule K hK ≅
      Region.piece localDiffeomorphismRule (f '' K) (hK.image_of_continuousOn (f.continuousOn.mono h)) := by
  let q : Map K (f '' K) := {
    partialHomeomorph := f
    source := h
    target := by
      rintro _ ⟨x,hx,rfl⟩
      exact f.map_source (h hx)
    maps := fun x hx => ⟨x,hx,rfl⟩
    back := by
      rintro _ ⟨x,hx,rfl⟩
      rwa [f.left_inv (h hx)] }
  refine Region.ofEtale q (Map.smooth_iff_exists_open.mpr ?_)
  exact ⟨⟨f.source, f.open_source, q.source, Subset.rfl, hf⟩,
    ⟨f.target, f.open_target, q.target, Subset.rfl, hi⟩⟩

variable (c : GluingChart p K L (X k))

def leftLeg (hK : IsCompact K) (hL : IsCompact L)
    (fl : ContMDiffOn smoothModel smoothModel ∞ c.left c.left.source)
    (il : ContMDiffOn smoothModel smoothModel ∞ c.left.symm c.left.target) :
    Region.piece localDiffeomorphismRule K hK ⟶ Region.piece localDiffeomorphismRule c.support (c.compact hK hL) :=
  (imageIso c.left c.first hK fl il).hom ≫ Region.incl subset_union_left

def rightLeg (hK : IsCompact K) (hL : IsCompact L)
    (fr : ContMDiffOn smoothModel smoothModel ∞ c.right c.right.source)
    (ir : ContMDiffOn smoothModel smoothModel ∞ c.right.symm c.right.target) :
    Region.piece localDiffeomorphismRule L hL ⟶ Region.piece localDiffeomorphismRule c.support (c.compact hK hL) :=
  (imageIso c.right c.second hL fr ir).hom ≫ Region.incl subset_union_right

variable {sheaves : StructureSheaves.{v,u,w} X} {action : Action (Rule.etale smoothModel X) sheaves}

theorem transport_glue [T2Space (X k)] (hp : p.Smooth smoothModel smoothModel)
    (fl : ContMDiffOn smoothModel smoothModel ∞ c.left c.left.source)
    (il : ContMDiffOn smoothModel smoothModel ∞ c.left.symm c.left.target)
    (fr : ContMDiffOn smoothModel smoothModel ∞ c.right c.right.source)
    (ir : ContMDiffOn smoothModel smoothModel ∞ c.right.symm c.right.target)
    (hS : S ⊆ K) (hT : T ⊆ L) (hK : IsCompact K) (hL : IsCompact L)
    (hs : IsCompact S) (ht : IsCompact T)
    {x : SectionGerm (sheaves i) K} {y : SectionGerm (sheaves j) L} {d : SectionGerm (sheaves i) S}
    (a : StructuredRegion.piece action hs d ⟶ StructuredRegion.piece action hK x)
    (b : StructuredRegion.piece action hs d ⟶ StructuredRegion.piece action hL y)
    (ha : a.val = Region.incl hS)
    (hb : b.val = (Region.ofEtale (A := Region.piece localDiffeomorphismRule S hs)
      (B := Region.piece localDiffeomorphismRule T ht) p hp).hom ≫ Region.incl hT) :
    ∃! z : SectionGerm (sheaves k) c.support,
      ∃ (m : StructuredRegion.piece action hK x ⟶ StructuredRegion.piece action (c.compact hK hL) z)
        (n : StructuredRegion.piece action hL y ⟶ StructuredRegion.piece action (c.compact hK hL) z),
        m.val = c.leftLeg hK hL fl il ∧ n.val = c.rightLeg hK hL fr ir ∧
          IsPushout a b m n := by
  let f := imageIso c.left c.first hK fl il
  let g := imageIso c.right c.second hL fr ir
  let q := imageIso c.left (hS.trans c.first) hs fl il
  have l : c.left '' S ⊆ c.left '' K := image_mono hS
  have r : c.left '' S ⊆ c.right '' L := c.gluingSubset_image.subset.trans (image_mono hT)
  refine StructuredRegion.transport_glue a b l r (c.intersection hS hT) f g q ?_ ?_
  · rw [ha]
    apply Region.mk_eq.mpr
    intro z _
    exact EventuallyEq.rfl
  · rw [hb]
    apply Region.mk_eq.mpr
    intro z hz
    filter_upwards [eventually_nhdsSet_iff_forall.mp c.agree z hz] with w hw
    exact congrArg some hw.symm

end Wormholes.Spatial.Germ.GluingChart
