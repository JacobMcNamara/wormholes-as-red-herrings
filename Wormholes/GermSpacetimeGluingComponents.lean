module

public import Wormholes.GermSpacetimeExterior
public import Wormholes.GermSpacetimeGluingEmpty
public import Wormholes.GermSpacetimeRealizedResult
public import Wormholes.SpatialGluingAndUnion

/-!
# Gluing along a finite disjoint union of spatial manifolds (§3.1)

The boundary identifications specify the common germ of spacetime.
We construct the glued 𝓧-structure, verify the pushout property
and identify the remaining boundary.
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
open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B C : Boundary.{z} N} {U V W : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
variable (q : FamilySum (fun i => Φ.obj (B.piece i))) {l : U ⟶ W} {r : V ⟶ W}


theorem exists_result [LocallyCompactSpace ModelSpace] {D : StructuredRegion action} (f : D ⟶ U) (g : D ⟶ V)
    (hf : Function.Injective (Region.point f.val))
    (hg : Function.Injective (Region.point g.val)) (hs : Region.Facing f.val g.val) :
    ∃ (Q : StructuredRegion action) (l : U ⟶ Q) (r : V ⟶ Q), Result f g l r := by
  rcases D.region.carrier.eq_empty_or_nonempty with he|hne
  · exact ⟨_,_,_,empty_result f g he⟩
  · exact ⟨_,_,_,(realize f g hf hg hne hs).result⟩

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
  let u := familySum (fun i => Φ.obj (B.piece i))
  obtain ⟨Q,l,r,e⟩ := exists_result (u.desc b) (u.desc c)
    (u.desc_injective h.outgoingEmbedded) (u.desc_injective k.incomingEmbedded) (u.facing (h.facing k))
  exact ⟨u.boundaryPushout e.pushout,IdentifiesBoundary.exterior u h k e⟩

end Wormholes.Spatial.Germ.Spacetime
