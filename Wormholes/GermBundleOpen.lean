module

public import Wormholes.GermBundleGermRepresentatives
public import Wormholes.GermFrameOpenMap

/-!
# Open representatives of bundle maps

For a nonempty source support the partial base map admits a total
representative. Shrinking the open domain of the lifted map ensures
that this representative is admissible and agrees with the original
partial map everywhere on that domain.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle.Frames

open Filter Set
open scoped Topology

universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G] {A B : RegionWithBundle action G}

theorem open_lift (U : Frames A) (V : Frames B) (p : Region.Rep A.base.region B.base.region)
    {a : A.Points → G} (ha : U.Lift V p a) (hne : A.support.Nonempty) :
    ∃ (f : A.Points → B.Points) (U₀ : Set A.Points) (V₀ : Set B.Points)
      (_ : IsOpen U₀) (_ : IsOpen V₀) (_ : A.support ⊆ U₀) (_ : B.support ⊆ V₀)
      (_ : MapsTo f A.support B.support) (h : MapsTo f U₀ V₀)
      (S : LocalSystem G U₀) (T : LocalSystem G V₀),
      EqOn p.run (some ∘ f) U₀ ∧ (∀ x ∈ U₀, admissibility.adm f x) ∧
      (∀ x y : U₀, S.chart x y = U.chart x.val y.val) ∧
      (∀ x y : V₀, T.chart x y = V.chart x.val y.val) ∧
      Continuous (fun x : U₀ => (⟨f x, h x.property⟩ : V₀)) ∧
      S.Intertwines T (fun x => ⟨f x, h x.property⟩) (fun x => a x.val) ∧
      Continuous (LocalSystem.mapTotal S T (fun x => ⟨f x, h x.property⟩) (fun x => a x.val)) := by
  obtain ⟨f,hf,hn,e⟩ := p.total hne
  obtain ⟨W,V₀,hw,hv,hs,ht,h,S,T,hS,hT,hc,hi,_⟩ :=
    FrameGerm.open_map U.presents.1 V.presents.1 hf
      (fun x hx => (hn x hx).mono fun _ k => admissibility.continuous k) ((U.lift_iff V p e a).mp ha)
  let D := {x | p.run x = some (f x) ∧ admissibility.adm f x}
  let U₀ := W ∩ interior D
  have hU : A.support ⊆ U₀ := by
    intro x hx
    exact ⟨hs hx, mem_interior_iff_mem_nhds.mpr ((e x hx).and (hn x hx))⟩
  have hD : U₀ ⊆ D := inter_subset_right.trans interior_subset
  have hw' : U₀ ⊆ W := inter_subset_left
  have h₀ : MapsTo f U₀ V₀ := fun _ hx => h (hw' hx)
  let ι := inclusion hw'
  have hι : Continuous ι := continuous_inclusion hw'
  let S₀ := S.pull ι hι
  have hc₀ : Continuous (fun x : U₀ => (⟨f x, h₀ x.property⟩ : V₀)) := hc.comp hι
  have hi₀ : S₀.Intertwines T (fun x => ⟨f x, h₀ x.property⟩) (fun x => a x.val) := by
    have eq := (S.pull_map ι hι).comp hi hι
    simp only [mul_one] at eq
    exact eq
  exact ⟨f,U₀,V₀,hw.inter isOpen_interior,hv,hU,ht,hf,h₀,S₀,T,
    fun _ hx => (hD hx).1, fun _ hx => (hD hx).2, fun x y => hS (ι x) (ι y),
    hT,hc₀,hi₀,(LocalSystem.continuous_mapTotal_iff S₀ T hc₀ _).mpr hi₀⟩

end Wormholes.Spatial.Germ.RegionWithBundle.Frames
