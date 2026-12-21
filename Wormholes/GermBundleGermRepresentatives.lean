module

public import Wormholes.GermBundleRegion
public import Wormholes.GermFrameNeighborhood
public import Wormholes.GermFrameAlong
public import Wormholes.GermRegionTotal

/-!
# Ambient bundle data for a bundle morphism

A chart over each ambient space is used only where it obeys the
local coherence law. Pulling back its rows along a representative
of the base germ allows us to express the bundle map as a germ,
including the case of an empty source and empty target.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set CategoryTheory
universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G]
variable {A B C D : RegionWithBundle action G}
open FrameGerm

abbrev Points (A : RegionWithBundle action G) := X A.base.region.index

structure Frames (A : RegionWithBundle action G) where
  chart : A.Points → A.Points → G
  presents : Presents A.support chart A.bundle

def frames (A : RegionWithBundle action G) [T2Space A.Points] [RegularSpace A.Points] : Frames A :=
  let h := exists_presentation A.base.region.compact A.bundle
  ⟨h.choose,h.choose_spec⟩

namespace Frames

variable (U : Frames A) (V : Frames B)
  (p : Region.Rep A.base.region B.base.region)

def along (V : Frames B) (p : Region.Rep A.base.region B.base.region)
    (x y : A.Points) : G :=
  (p.run x).elim 1 fun u => (p.run y).elim 1 (V.chart u)

def Lift (a : A.Points → G) : Prop :=
  ∀ x ∈ A.support, Matches U.chart (V.along p) a x

theorem lift_iff {f : A.Points → B.Points}
    (e : ∀ x ∈ A.support, p.run =ᶠ[𝓝 x] (some ∘ f)) (a : A.Points → G) :
    U.Lift V p a ↔ ∀ x ∈ A.support, Matches U.chart (fun s t => V.chart (f s) (f t)) a x := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply eventually_congr
  filter_upwards [e x hx] with y hy
  unfold along
  rw [(e x hx).self_of_nhds,hy]
  rfl

theorem support_map (a : A.Points → G) (h : U.Lift V p a) :
    A.bundle.Intertwines B.bundle (Region.point (Region.mk p)) (fun x => a x.val) := by
  rcases A.base.region.carrier.eq_empty_or_nonempty with he|hne
  · intro x
    exact (notMem_empty _ (he.subset x.property)).elim
  obtain ⟨f,hf,hn,e⟩ := p.total hne
  have eh : Region.point (Region.mk p) = fun x => ⟨f x.val,hf x.property⟩ := by
    funext x
    exact Subtype.ext (Option.some.inj
      ((Region.point_mk p x).symm.trans (e x x.property).self_of_nhds))
  rw [eh]
  exact intertwines_along U.presents V.presents f hf
    (fun x hx => (hn x hx).mono fun _ k => admissibility.continuous k) (fun _ => rfl)
    ((U.lift_iff V p e a).mp h)

theorem extend [T2Space A.Points] [RegularSpace A.Points] {a : A.support → G}
    (h : A.bundle.Intertwines B.bundle (Region.point (Region.mk p)) a) :
    ∃ b : A.Points → G, (∀ x : A.support, b x.val = a x) ∧ U.Lift V p b := by
  rcases A.base.region.carrier.eq_empty_or_nonempty with he|hne
  · refine ⟨fun _ => 1,fun x => (notMem_empty _ (he.subset x.property)).elim,
      fun x hx => (notMem_empty x (he.subset hx)).elim⟩
  obtain ⟨f,hf,hn,e⟩ := p.total hne
  have eh : Region.point (Region.mk p) = fun x => ⟨f x.val,hf x.property⟩ := by
    funext x
    exact Subtype.ext (Option.some.inj
      ((Region.point_mk p x).symm.trans (e x x.property).self_of_nhds))
  rw [eh] at h
  obtain ⟨b,hl,hr⟩ := extend_along A.base.region.compact U.presents V.presents f hf
    (fun x hx => (hn x hx).mono fun _ k => admissibility.continuous k) h
  exact ⟨b,hl,(U.lift_iff V p e b).mpr hr⟩

end Frames

end Wormholes.Spatial.Germ.RegionWithBundle
