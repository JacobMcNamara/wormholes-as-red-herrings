module

public import Wormholes.GermSpacetime
public import Wormholes.GermDoubleSmooth
public import Wormholes.GermHausdorffGluing
public import Wormholes.GermFacing
public import Wormholes.GermGluingFrontier

/-!
# A smooth ambient manifold for the glued region

Shrink the overlap representing the given germ. Use an open
part of the quotient by the graph of the transition map that
contains the images of both compact regions. The two open
embeddings supply the smooth charts.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
variable {X Y Z : Spacetime.{u} smoothModel} {S K : Set X.space} {T L : Set Y.space} {p : Map S T}


structure Join (p : Map S T) (K : Set X.space) (L : Set Y.space) where
  ambient : Spacetime.{u} smoothModel
  chart : GluingChart p K L ambient.space
  fl : ContMDiffOn smoothModel smoothModel ∞ chart.left chart.left.source
  il : ContMDiffOn smoothModel smoothModel ∞ chart.left.symm chart.left.target
  fr : ContMDiffOn smoothModel smoothModel ∞ chart.right chart.right.source
  ir : ContMDiffOn smoothModel smoothModel ∞ chart.right.symm chart.right.target

theorem exists_join [LocallyCompactSpace ModelSpace] (hp : p.Smooth smoothModel smoothModel)
    (hK : IsCompact K) (hL : IsCompact L) (hs : IsCompact S) (hS : S ⊆ K) (hT : T ⊆ L)
    (hne : S.Nonempty) (hm : ∀ᶠ x in 𝓝ˢ S, x ∈ K → p.partialHomeomorph x ∈ L → x ∈ S) :
    Nonempty (Join p K L) := by
  obtain ⟨e,U,V,hu,hv,hku,hlv,hse,eq,hmeet,hg,hf,hi⟩ := hp.prepare hK hL hs hm
  let W := Double.patch e U V
  have hw : IsOpen W := Double.patch_open e hu hv
  have hk : K ⊆ Double.left e ⁻¹' W :=
    fun x hx => Or.inl ⟨x,hku hx,rfl⟩
  have hl : L ⊆ Double.right e ⁻¹' W :=
    fun y hy => Or.inr ⟨y,hlv hy,rfl⟩
  obtain ⟨x,hx⟩ := hne
  let _ : Nonempty X.space := ⟨x⟩
  let _ : Nonempty Y.space := ⟨p.partialHomeomorph x⟩
  let _ : Nonempty W := ⟨Double.left e x,hk (hS hx)⟩
  let _ : T2Space W := Double.t2_patch e hg
  obtain ⟨charts,hman,fl,il,fr,ir⟩ := Double.atlas e hw hf hi
  let _ : ChartedSpace ModelSpace W := charts
  let _ : IsManifold smoothModel ∞ W := hman
  let Z : Spacetime.{u} smoothModel := { space := W }
  exact ⟨⟨Z,Double.gluingChart e hw p hS hT hk hl hse eq hmeet,fl,il,fr,ir⟩⟩

variable {s : Sides S} {t : Sides T}

def join [LocallyCompactSpace ModelSpace] (hp : p.Smooth smoothModel smoothModel)
    (hK : IsCompact K) (hL : IsCompact L) (hs : IsCompact S) (hne : S.Nonempty)
    (ho : s.Outgoing K) (hi : t.Incoming L) (hc : p.Carries s t) : Join p K L :=
  (exists_join hp hK hL hs ho.subset hi.subset hne (hc.meet ho hi)).some

namespace Join
variable (q : Join p K L)

theorem gluingSubset_interior (ho : s.Outgoing K) (hi : t.Incoming L) (hc : p.Carries s t) :
    q.chart.left '' S ⊆ interior q.chart.support :=
  q.chart.gluingSubset_interior ho.subset (hc.fill ho hi)

theorem boundary (hK : IsCompact K) (hL : IsCompact L)
    (ho : s.Outgoing K) (hi : t.Incoming L) (hc : p.Carries s t) :
    frontier q.chart.support =
      q.chart.left '' (frontier K \ S) ∪ q.chart.right '' (frontier L \ T) :=
  q.chart.frontier_eq hK hL ho.subset hi.subset (hc.fill ho hi)

end Join

end Wormholes.Spatial.Germ.Spacetime
