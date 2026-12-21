module

public import Wormholes.SourceGermSum
public import Wormholes.SourceGermSide

/-!
# Combining arrows of time on disjoint unions
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Filter Wormholes.Spatial.Germ
open scoped Topology

namespace SideSum
variable {X Y : Type*} {S : Set X} {T : Set Y}

def together (S : Set X) (T : Set Y) : Set (X ⊕ Y) :=
  Sum.inl '' S ∪ Sum.inr '' T

theorem together_left (x : X) : Sum.inl x ∈ together S T ↔ x ∈ S := by
  simp [together]

theorem together_right (y : Y) : Sum.inr y ∈ together S T ↔ y ∈ T := by
  simp [together]

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem together_closure {U : Set X} {V : Set Y}
    (h : S ⊆ closure U) (k : T ⊆ closure V) : together S T ⊆ closure (together U V) := by
  rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
  · exact closure_mono Set.subset_union_left
      (image_closure_subset_closure_image continuous_inl ⟨x,h hx,rfl⟩)
  · exact closure_mono Set.subset_union_right
      (image_closure_subset_closure_image continuous_inr ⟨y,k hy,rfl⟩)

def togetherSides (u : Sides S) (v : Sides T) : Sides (together S T) where
  future := together u.future v.future
  past := together u.past v.past
  open_future := (isOpenMap_inl _ u.open_future).union (isOpenMap_inr _ v.open_future)
  open_past := (isOpenMap_inl _ u.open_past).union (isOpenMap_inr _ v.open_past)
  accum_future := together_closure u.accum_future v.accum_future
  accum_past := together_closure u.accum_past v.accum_past
  local_sides := by
    rintro (x | y) h
    · rw [nhds_inl, eventually_map]
      simp only [together_left]
      exact u.local_sides x (together_left x |>.mp h)
    · rw [nhds_inr, eventually_map]
      simp only [together_right]
      exact v.local_sides y (together_right y |>.mp h)

end SideSum

open SideSum

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z D S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

def sumSides (u : Sides X.carrier) (v : Sides Y.carrier) : Sides (sum X Y).carrier :=
  togetherSides u v

theorem OmitsSide.precomp {a : germOf S ⟶ germOf Z} {W : Set S.ambient.base.space}
    (h : OmitsSide a W) (i : X ⟶ S) :
    OmitsSide ((germFunctor).map i ≫ a) (i.arrow.base.toFun ⁻¹' W) := by
  obtain ⟨T,s,hs,p,e,ho⟩ := h
  obtain ⟨U,u,hu,v,hv⟩ := pull_shrink i s hs
  refine ⟨U,u,hu,v ≫ p,?_,?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, hv, Functor.map_comp, Category.assoc, e,
      Functor.map_comp]
  · intro z
    change p.arrow.base (v.arrow.base z) ∈ Z.carrier ↔ (u ≫ i).arrow.base z ∉ W
    rw [hv]
    exact ho _

private theorem omits_on_image {a : germOf S ⟶ germOf Z} {W : Set S.ambient.base.space}
    (s : D ⟶ S) (hs : shrink sources s) (p : D ⟶ Z) (e : (germFunctor).map s ≫ a = (germFunctor).map p)
    (i : X ⟶ S) (h : OmitsSide ((germFunctor).map i ≫ a) (i.arrow.base.toFun ⁻¹' W))
    (z : D.ambient.base.space) (hz : s.arrow.base z ∈ i.arrow.base.toFun '' X.carrier) :
    ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ Z.carrier ↔ s.arrow.base w ∉ W := by
  obtain ⟨U,u,hu,v,hv⟩ := pull_shrink i s hs
  have eu : (germFunctor).map u ≫ (germFunctor).map i ≫ a = (germFunctor).map (v ≫ p) := by
    rw [← Category.assoc, ← Functor.map_comp, hv, Functor.map_comp, Category.assoc, e,
      Functor.map_comp]
  obtain ⟨y,hy,ey⟩ := hz
  obtain ⟨x,hx,ex⟩ := hu.2 hy
  have exz : v.arrow.base x = z := by
    apply hs.1
    change (v ≫ s).arrow.base x = s.arrow.base z
    rw [← hv]
    exact (congrArg i.arrow.base.toFun ex).trans ey
  rw [← exz, ← v.arrow.base.etale.isOpenMap.map_nhds_eq v.arrow.base.continuous.continuousAt,
    eventually_map]
  filter_upwards [h.on_rep u hu (v ≫ p) eu x hx] with w hw
  change (v ≫ p).arrow.base w ∈ Z.carrier ↔ (v ≫ s).arrow.base w ∉ W
  rw [← hv]
  exact hw

private theorem omits_together (U : Set X.ambient.base.space) (V : Set Y.ambient.base.space)
    (a : germOf (sum X Y) ⟶ germOf Z) :
    OmitsSide a (together U V) ↔
      OmitsSide ((germFunctor).map (sumLeft X Y) ≫ a) U ∧ OmitsSide ((germFunctor).map (sumRight X Y) ≫
        a) V := by
  have e₁ : (sumLeft X Y).arrow.base.toFun ⁻¹' together U V = U :=
    Set.ext fun x => together_left x
  have e₂ : (sumRight X Y).arrow.base.toFun ⁻¹' together U V = V :=
    Set.ext fun y => together_right y
  constructor
  · intro h
    exact ⟨e₁ ▸ h.precomp (sumLeft X Y),e₂ ▸ h.precomp (sumRight X Y)⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨D,s,hs,p,e⟩ := representative a
    apply OmitsSide.of_eventually s hs p e
    intro z hz
    rcases s.valid hz with h | h
    · exact omits_on_image s hs p e (sumLeft X Y) (e₁.symm ▸ hl) z h
    · exact omits_on_image s hs p e (sumRight X Y) (e₂.symm ▸ hr) z h

theorem omitsSide_sum_future (u : Sides X.carrier) (v : Sides Y.carrier)
    (a : germOf (sum X Y) ⟶ germOf Z) :
    OmitsSide a (sumSides u v).future ↔
      OmitsSide ((germFunctor).map (sumLeft X Y) ≫ a) u.future ∧
      OmitsSide ((germFunctor).map (sumRight X Y) ≫ a) v.future :=
  omits_together u.future v.future a

theorem omitsSide_sum_past (u : Sides X.carrier) (v : Sides Y.carrier)
    (a : germOf (sum X Y) ⟶ germOf Z) :
    OmitsSide a (sumSides u v).past ↔
      OmitsSide ((germFunctor).map (sumLeft X Y) ≫ a) u.past ∧
      OmitsSide ((germFunctor).map (sumRight X Y) ≫ a) v.past :=
  omits_together u.past v.past a

end Wormholes.Source.SmoothStack.GermRep
