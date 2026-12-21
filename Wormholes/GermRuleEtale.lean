module

public import Wormholes.GermRuleSmooth
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph -- to unfold IsLocalDiffeomorphAt

/-!
# The local diffeomorphism rule for compact regions

Agreement near a point preserves local invertibility by restriction of
a partial diffeomorphism. For a smooth representative of a germ, shrink
both its source and its target to obtain the local diffeomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter Set
open scoped Topology Manifold ContDiff

universe v u
variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ModelSpace M] [ChartedSpace ModelSpace N]

namespace Rule

theorem etale_congr {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt smoothModel smoothModel ∞ f x) (h : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt smoothModel smoothModel ∞ g x := by
  obtain ⟨p, hx, hp⟩ := hf
  obtain ⟨U, hu, ho, hx'⟩ := mem_nhds_iff.mp h
  let e := p.toOpenPartialHomeomorph.restrOpen U ho
  let q : PartialDiffeomorph smoothModel smoothModel M N ∞ := {
    __ := e
    contMDiffOn_toFun := p.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := p.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨q, ⟨hx, hx'⟩, ?_⟩
  intro y hy
  exact (show f y = g y from hu hy.2).symm.trans (hp hy.1)

def etale (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (X : D → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)] : Rule X where
  adm f x := IsLocalDiffeomorphAt smoothModel smoothModel ∞ f x
  continuous h := h.contMDiffAt.continuousAt
  congr := etale_congr
  identity x := (Diffeomorph.refl smoothModel _ ∞).isLocalDiffeomorph x
  comp h k := h.comp smoothModel _ k

theorem etale_smooth {X : D → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ModelSpace (X i)] {i j : D} {f : X i → X j} {x : X i}
    (h : (etale smoothModel X).adm f x) : (smooth smoothModel X).adm f x :=
  IsLocalDiffeomorphAt.contMDiffAt h

end Rule

namespace Map.Smooth

variable {S : Set M} {T : Set N} {p : Map S T}

theorem etale_forward (hp : Smooth smoothModel smoothModel p) (x : M) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt smoothModel smoothModel ∞ p.partialHomeomorph y := by
  obtain ⟨U, hu, hsu, _, hf⟩ := hp.open_source
  obtain ⟨V, hv, htv, _, hg⟩ := hp.open_target
  let e := ((p.partialHomeomorph.restrOpen U hu).symm.restrOpen V hv).symm
  let q : PartialDiffeomorph smoothModel smoothModel M N ∞ := {
    __ := e
    contMDiffOn_toFun := hf.mono (fun _ h => h.1.2)
    contMDiffOn_invFun := hg.mono inter_subset_right }
  have hq : x ∈ q.source := ⟨⟨p.source hx, hsu hx⟩, htv (p.maps hx)⟩
  filter_upwards [q.open_source.mem_nhds hq] with y hy
  exact ⟨q, hy, fun _ _ => rfl⟩

theorem etale_inverse (hp : Smooth smoothModel smoothModel p) (x : N) (hx : x ∈ T) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt smoothModel smoothModel ∞ p.partialHomeomorph.symm y :=
  hp.symm.etale_forward x hx

end Map.Smooth

end Wormholes.Spatial.Germ
