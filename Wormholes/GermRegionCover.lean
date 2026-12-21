module

public import Wormholes.GermRegionPoints
public import Wormholes.GermRuleEtale

/-!
# Agreement of maps on a covering family of germs

Local diffeomorphisms take neighborhoods to neighborhoods. Thus it
suffices to cover just the points of the compact set with the images
of the given components to detect agreement of maps as germs.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

def Rule.LocallyOpen (admissibility : Rule X) : Prop :=
  ∀ {i j : I} {f : X i → X j} {x : X i}, admissibility.adm f x → 𝓝 (f x) ≤ (𝓝 x).map f

open scoped Manifold ContDiff

theorem Rule.etale_open {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
    [NormedSpace ℝ VectorSpace]
    [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (X : I → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)] :
    (Rule.etale smoothModel X).LocallyOpen := by
  intro i j f x hf
  have h : IsLocalDiffeomorphAt smoothModel smoothModel ∞ f x := hf
  intro s hs
  have he : ∀ᶠ z in 𝓝 x, f z ∈ s := hs
  have hi : Tendsto h.localInverse (𝓝 (f x)) (𝓝 x) := by
    have hh := h.continuousAt_localInverse.tendsto
    rwa [show h.localInverse (f x) = x from h.localInverse_eventuallyEq_left.self_of_nhds] at hh
  change ∀ᶠ z in 𝓝 (f x), z ∈ s
  filter_upwards [hi.eventually he,h.localInverse_eventuallyEq_right] with z hz ez
  exact (show f (h.localInverse z) = z from ez) ▸ hz

namespace Region

theorem Rep.agree_at_image (h : admissibility.LocallyOpen) (p : Rep A B) (q r : Rep B C)
    (e : (p.comp q).Agree (p.comp r)) (x : A.carrier) :
    q.run =ᶠ[𝓝 (Region.point (Region.mk p) x).val] r.run := by
  obtain ⟨f,hf,_,af⟩ := p.localMap x x.property
  have he : (Region.point (Region.mk p) x).val = f x :=
    Option.some.inj ((point_mk p x).symm.trans hf.self_of_nhds)
  rw [he]
  apply Eventually.filter_mono (h af.self_of_nhds)
  rw [eventually_map]
  filter_upwards [hf,e x x.property] with y hy ey
  change (p.run y).bind q.run = (p.run y).bind r.run at ey
  rw [hy] at ey
  exact ey

theorem joint_of_cover (h : admissibility.LocallyOpen) {ι : Type*} {U : ι → Region admissibility}
    (a : ∀ j, U j ⟶ A) (ha : ∀ x : A.carrier, ∃ j y, point (a j) y = x)
    {f g : A ⟶ B} (e : ∀ j, a j ≫ f = a j ≫ g) : f = g := by
  obtain ⟨q,rfl⟩ := presentation f
  obtain ⟨r,rfl⟩ := presentation g
  apply mk_eq.mpr
  intro x hx
  obtain ⟨j,y,hy⟩ := ha ⟨x,hx⟩
  obtain ⟨p,hp⟩ := presentation (a j)
  have he := e j
  rw [← hp,mk_comp,mk_comp,mk_eq] at he
  have ha' := p.agree_at_image h q r he y
  rw [hp,hy] at ha'
  exact ha'

end Region

end Wormholes.Spatial.Germ
