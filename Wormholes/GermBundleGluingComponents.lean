module

public import Wormholes.GermBundleOutgoingRegions
public import Wormholes.GermBundleFamily
public import Wormholes.GermBundleJoin

/-!
# Gluing all components with their bundle identifications

Apply the gluing construction to the disjoint union of boundary
components. Forgetting the bundle gives the corresponding gluing
of the underlying regions with 𝓧-structure.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open Outward Outward.ComponentMaps Spacetime
universe z t
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle action G}
  {A B C : Boundary.{z} N} {U V W : RegionWithBundle action G}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}

variable (q : FamilySum (fun i => Φ.obj (B.piece i))) {l : U ⟶ W} {r : V ⟶ W}

def FamilySum.boundaryPushout (h : IsPushout (q.desc b) (q.desc c) l r) : BoundaryPushout b c where
  apex := W
  leftMap := l
  rightMap := r
  match_ends := by
    funext i
    change b i ≫ l = c i ≫ r
    rw [← q.leg_desc b i, ← q.leg_desc c i,Category.assoc,Category.assoc,h.w]
  universal := by
    intro Z f g hfg
    have he : q.desc b ≫ f = q.desc c ≫ g := by
      apply q.ext
      intro i
      rw [← Category.assoc,← Category.assoc,q.leg_desc,q.leg_desc]
      exact congrFun hfg i
    obtain ⟨m,hl,hr⟩ := h.exists_desc f g he
    exact ⟨m,⟨hl,hr⟩,fun _ h' => h.hom_ext (h'.1.trans hl.symm) (h'.2.trans hr.symm)⟩

theorem IdentifiesBoundary.exists_gluing [LocallyCompactSpace ModelSpace]
    (h : IdentifiesBoundary boundaryModel σ a b) (k : IdentifiesBoundary boundaryModel σ c d) :
    ∃ m : BoundaryPushout b c, IdentifiesBoundary boundaryModel σ (post Φ a m.leftMap)
      (post Φ d m.rightMap) := by
  unfold IdentifiesBoundary at h k
  let u := familySum (fun i => Φ.obj (B.piece i))
  have hi : Function.Injective (Region.point (u.desc b).down.val) := by
    rw [u.desc_down]
    exact u.base.desc_injective h.outgoingEmbedded
  have hj : Function.Injective (Region.point (u.desc c).down.val) := by
    rw [u.desc_down]
    exact u.base.desc_injective k.incomingEmbedded
  have hh : Region.Facing (u.desc b).down.val (u.desc c).down.val := by
    rw [u.desc_down,u.desc_down]
    exact u.base.facing (h.facing k)
  obtain ⟨Q,l,r,p,e⟩ := exists_result (u.desc b) (u.desc c) hi hj hh
  rw [u.desc_down,u.desc_down] at e
  exact ⟨u.boundaryPushout p,Spacetime.IdentifiesBoundary.exterior u.base h k e⟩

variable (o : Spacetime.RespectsArrowOfTime (baseInterface forgetArrow) σ)

include o in
theorem closed_under_gluing [LocallyCompactSpace ModelSpace] (boundaryModel : Set ModelSpace) :
    (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).realization.ClosedUnderGluing forgetArrow := by
  intro A B C g f
  obtain ⟨U,a,b,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨V,c,d,hg,k⟩ := exists_boundaryIdentifications o g
  obtain ⟨m,hm⟩ := h.exists_gluing k
  obtain ⟨z,hz⟩ := represents_of_identifiesBoundary o hm
  exact ⟨z,U,V,a,b,c,d,m,hf,hg,hz⟩

end Wormholes.Spatial.Germ.RegionWithBundle
