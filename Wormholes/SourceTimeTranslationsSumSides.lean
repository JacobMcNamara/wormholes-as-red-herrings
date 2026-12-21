module

public import Wormholes.SourceTimeTranslationsPair
public import Wormholes.SourceGermSumSides

/-!
# Future and past on the two summands of a disjoint union

The two inclusions preserve the time coordinate. The local
condition on each side can be checked on the summands since
their images are open and cover the ambient 𝓧-manifold.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Pair

open CategoryTheory Set Filter Wormholes.Spatial.Germ
open scoped Topology

universe u v h v' u' b c d
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} {P' : Type c} {R : Type d}
  [TopologicalSpace SpatialFactor] [TopologicalSpace P'] [TopologicalSpace R]
  {translations₁ : TimeTranslationsOnProduct sources SpatialFactor} {translations₂ :
    TimeTranslationsOnProduct sources P'} {translations₃ : TimeTranslationsOnProduct sources R}
    {X : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

private theorem omits_at {U : sources.GermRep} (i : translations₁.Inclusion translations₃) (B : Set ℝ)
    {f : germOf translations₃.zeroSlice ⟶ germOf X} (s : U ⟶ translations₃.zeroSlice) (hs : shrink sources s)
      (p : U ⟶ X)
    (e : (germs sources).map s ≫ f = (germs sources).map p)
    (h : OmitsSide (i.zeroSlice ≫ f) {x | (translations₁.coordinates x).1 ∈ B})
    (z : U.ambient.base.space) (hz : z ∈ U.carrier)
    (hi : s.arrow.base z ∈ range i.app.base.toFun) :
    ∀ᶠ w in 𝓝 z, p.arrow.base w ∈ X.carrier ↔ (translations₃.coordinates (s.arrow.base w)).1 ∉ B := by
  obtain ⟨V, u, hu, v, he⟩ := pull_shrink i.zeroSliceArrow s hs
  have eq : (germs sources).map u ≫ i.zeroSlice ≫ f = (germs sources).map (v ≫ p) := by
    unfold Inclusion.zeroSlice
    rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp, Category.assoc, e,
      Functor.map_comp]
  obtain ⟨x, hx⟩ := hi
  have hzeroSlice := (i.zeroSlice_iff x).mp (hx.symm ▸ s.valid hz)
  obtain ⟨y, hy, ey⟩ := hu.2 hzeroSlice
  have ev : v.arrow.base y = z := by
    apply hs.1
    change (v ≫ s).arrow.base y = s.arrow.base z
    rw [← he]
    exact (congrArg i.app.base.toFun ey).trans hx
  rw [← ev, ← v.arrow.base.etale.isOpenMap.map_nhds_eq v.arrow.base.continuous.continuousAt,
    eventually_map]
  filter_upwards [h.on_rep u hu (v ≫ p) eq y hy] with w hw
  change (v ≫ p).arrow.base w ∈ X.carrier ↔ (translations₃.coordinates ((v ≫ s).arrow.base w)).1 ∉ B
  rw [← he]
  change (v ≫ p).arrow.base w ∈ X.carrier ↔ (translations₃.coordinates (i.app.base (u.arrow.base w))).1 ∉ B
  rw [i.time]
  exact hw

private theorem restrict_time (i : translations₁.Inclusion translations₃) (B : Set ℝ)
    {f : germOf translations₃.zeroSlice ⟶ germOf X}
    (h : OmitsSide f {x | (translations₃.coordinates x).1 ∈ B}) :
    OmitsSide (i.zeroSlice ≫ f) {x | (translations₁.coordinates x).1 ∈ B} := by
  have e : i.zeroSliceArrow.arrow.base.toFun ⁻¹' {x | (translations₃.coordinates x).1 ∈ B} =
      {x | (translations₁.coordinates x).1 ∈ B} := Set.ext fun x => by
    change (translations₃.coordinates (i.app.base x)).1 ∈ B ↔ (translations₁.coordinates x).1 ∈ B
    rw [i.time]
  rw [← e]
  exact h.precomp i.zeroSliceArrow

variable (j : translations₁.Pair translations₂ translations₃)

theorem omits_time (B : Set ℝ) (f : germOf translations₃.zeroSlice ⟶ germOf X) :
    OmitsSide f {x | (translations₃.coordinates x).1 ∈ B} ↔
      OmitsSide (j.leftInclusion.zeroSlice ≫ f) {x | (translations₁.coordinates x).1 ∈ B} ∧
      OmitsSide (j.rightInclusion.zeroSlice ≫ f) {x | (translations₂.coordinates x).1 ∈ B} := by
  constructor
  · exact fun h => ⟨restrict_time j.leftInclusion B h, restrict_time j.rightInclusion B h⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨U, s, hs, p, e⟩ := representative f
    apply OmitsSide.of_eventually s hs p e
    intro z hz
    rcases j.cover (s.arrow.base z) with h | h
    · exact omits_at j.leftInclusion B s hs p e hl z hz h
    · exact omits_at j.rightInclusion B s hs p e hr z hz h

theorem omits_future (f : germOf translations₃.zeroSlice ⟶ germOf X) :
    OmitsSide f (translations₃.coordinates ⁻¹' (Cylinder.sides R).future) ↔
      OmitsSide (j.leftInclusion.zeroSlice ≫ f) (translations₁.coordinates ⁻¹' (Cylinder.sides
        SpatialFactor).future) ∧
      OmitsSide (j.rightInclusion.zeroSlice ≫ f) (translations₂.coordinates ⁻¹' (Cylinder.sides P').future) :=
  j.omits_time (Ioi 0) f

theorem omits_past (f : germOf translations₃.zeroSlice ⟶ germOf X) :
    OmitsSide f (translations₃.coordinates ⁻¹' (Cylinder.sides R).past) ↔
      OmitsSide (j.leftInclusion.zeroSlice ≫ f) (translations₁.coordinates ⁻¹' (Cylinder.sides
        SpatialFactor).past) ∧
      OmitsSide (j.rightInclusion.zeroSlice ≫ f) (translations₂.coordinates ⁻¹' (Cylinder.sides P').past) :=
  j.omits_time (Iio 0) f

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Pair
