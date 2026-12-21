module

public import Wormholes.SourceSum
public import Wormholes.SourceGermEmpty
public import Wormholes.SourceGermUnion
public import Wormholes.SourceGermPoints
public import Wormholes.SpatialGluingIso

/-!
# Disjoint unions of compact germs of spacetime

Both summands embed as the restrictions to their images in the ambient
disjoint union. These two images have empty intersection, so their union
is a coproduct in the germ category, with the original inclusion maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

variable (X Y : sources.GermRep)

/-- A subset and its image under an ambient open embedding define
isomorphic germs. -/
def imageArrow {M : sources.XManifold} (i : X.ambient ⟶ M) :
    X ⟶ onSet M (i.base.toFun '' X.carrier) :=
  ⟨i, fun x hx => ⟨x,hx,rfl⟩⟩

theorem imageArrow_shrink {M : sources.XManifold} (i : X.ambient ⟶ M)
    (hi : Function.Injective i.base.toFun) : shrink sources (imageArrow X i) :=
  ⟨hi, fun _ hx => hx⟩

def ambientImageIso {M : sources.XManifold} (i : X.ambient ⟶ M) (hi : Function.Injective i.base.toFun) :
    (germs sources).obj X ≅ (germs sources).obj (onSet M (i.base.toFun '' X.carrier)) := by
  let _ := shrink_iso _ (imageArrow_shrink X i hi)
  exact asIso ((germs sources).map (imageArrow X i))

local notation "sumCone" => Source.sumCone X.ambient Y.ambient
abbrev sumImageLeft : Set (sumCone).apex.base.space := (sumCone).leftMap.base.toFun '' X.carrier
abbrev sumImageRight : Set (sumCone).apex.base.space := (sumCone).rightMap.base.toFun '' Y.carrier
local notation "leftImage" => sumImageLeft X Y
local notation "rightImage" => sumImageRight X Y

def sum : sources.GermRep := onSet (sumCone).apex (leftImage ∪ rightImage)

def sumLeft : X ⟶ sum X Y :=
  imageArrow X (sumCone).leftMap ≫ enlarge (sumCone).apex (Set.subset_union_left : leftImage ⊆ leftImage ∪ rightImage)

def sumRight : Y ⟶ sum X Y :=
  imageArrow Y (sumCone).rightMap ≫ enlarge (sumCone).apex (Set.subset_union_right : rightImage ⊆ leftImage ∪ rightImage)

theorem sumLeft_arrow : (sumLeft X Y).arrow = (sumCone).leftMap := Category.comp_id _
theorem sumRight_arrow : (sumRight X Y).arrow = (sumCone).rightMap := Category.comp_id _

theorem sum_images_disjoint : leftImage ∩ rightImage = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨⟨x,_,rfl⟩,y,_,hy⟩
  change Sum.inr y = Sum.inl x at hy
  cases hy

variable {X Y}

theorem sum_compact (hX : IsCompact X.carrier) (hY : IsCompact Y.carrier) :
    IsCompact (sum X Y).carrier :=
  (hX.image (sumCone).leftMap.base.continuous).union (hY.image (sumCone).rightMap.base.continuous)

/-- Inside a fixed 𝓧-manifold, the union of two disjoint compact subsets
represents their coproduct. -/
def disjointCone {M : sources.XManifold} {K L : Set M.base.space} (hK : IsCompact K)
    (hL : IsCompact L) (hd : K ∩ L = ∅) :
    Outward.UnionCone ((germs sources).obj (onSet M K)) ((germs sources).obj (onSet M L)) where
  apex := (germs sources).obj (onSet M (K ∪ L))
  leftMap := sub M Set.subset_union_left
  rightMap := sub M Set.subset_union_right
  universal := by
    intro T f g
    have po := disjoint_union_pushout (M := M) hK hL hd
    let ini := empty_initial (onSet M (K ∩ L)) hd
    obtain ⟨m,hl,hr⟩ := po.exists_desc f g (ini.hom_ext _ _)
    exact ⟨m,⟨hl,hr⟩,fun _ e => po.hom_ext (e.1.trans hl.symm) (e.2.trans hr.symm)⟩

variable (hX : IsCompact X.carrier) (hY : IsCompact Y.carrier)

/-- The coproduct of the two germs computed in the category of all germs. -/
def germSumCone :
    Outward.UnionCone ((germs sources).obj X) ((germs sources).obj Y) :=
  (disjointCone (M := (sumCone).apex) (hX.image (sumCone).leftMap.base.continuous)
    (hY.image (sumCone).rightMap.base.continuous) (sum_images_disjoint X Y)).rebase
    (ambientImageIso X (sumCone).leftMap Sum.inl_injective).symm
    (ambientImageIso Y (sumCone).rightMap Sum.inr_injective).symm

theorem germSumCone_apex : (germSumCone hX hY).apex = (germs sources).obj (sum X Y) := rfl

theorem germSumCone_left : (germSumCone hX hY).leftMap = (germs sources).map (sumLeft X Y) :=
  ((germs sources).map_comp _ _).symm

theorem germSumCone_right : (germSumCone hX hY).rightMap = (germs sources).map (sumRight X Y) :=
  ((germs sources).map_comp _ _).symm

theorem germSumCone_cover (z : (sum X Y).carrier) :
    (∃ x : X.carrier, point (Y := sum X Y) (germSumCone hX hY).leftMap x = z) ∨
    (∃ y : Y.carrier, point (Y := sum X Y) (germSumCone hX hY).rightMap y = z) := by
  rw [germSumCone_left, germSumCone_right]
  rcases z.property with ⟨x,hx,e⟩ | ⟨y,hy,e⟩
  · refine Or.inl ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    rw [point_map_val, sumLeft_arrow]
    exact e
  · refine Or.inr ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    rw [point_map_val, sumRight_arrow]
    exact e

end Wormholes.Source.SmoothStack.GermRep
