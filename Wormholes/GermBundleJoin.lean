module

public import Wormholes.GermBundleSum
public import Wormholes.GermSpacetimeGluingPair

/-!
# Gluing with prescribed bundle maps on the common boundary

The two compact regions cover the glued manifold and are closed in
it. Descent gives a principal bundle and the isomorphisms over each
region. The universal property includes compatibility with the bundle maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open Spacetime
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {A B C D K Q : RegionWithBundle action G}
open Outward
variable {f g : D ⟶ K}

theorem exists_result [LocallyCompactSpace ModelSpace] (f : D ⟶ A) (g : D ⟶ B)
    (hf : Function.Injective (Region.point f.down.val))
    (hg : Function.Injective (Region.point g.down.val)) (hs : Region.Facing f.down.val g.down.val) :
    ∃ (W : RegionWithBundle action G) (l : A ⟶ W) (r : B ⟶ W), IsPushout f g l r ∧
      Spacetime.Result f.down g.down l.down r.down := by
  obtain ⟨W,l,r,h,k⟩ := Spacetime.exists_pair f.down g.down hf hg hs
  let s := span f g h.pushout k
  exact ⟨s.apex,s.leftMap,s.rightMap,s.pushout,h⟩

variable (a : C ⟶ A) (b : D ⟶ A)

def pairDesc : (sum C D).apex ⟶ A := ((sum C D).universal a b).choose

theorem pairDesc_left : (sum C D).leftMap ≫ pairDesc a b = a :=
  ((sum C D).universal a b).choose_spec.1.1

theorem pairDesc_right : (sum C D).rightMap ≫ pairDesc a b = b :=
  ((sum C D).universal a b).choose_spec.1.2

theorem pairDesc_down : (pairDesc a b).down = Spacetime.pairDesc a.down b.down := by
  apply (Spacetime.sumCone C.base D.base).ext
  · rw [Spacetime.pairDesc_left]
    exact congrArg (fun f : C ⟶ A => f.down) (pairDesc_left a b)
  · rw [Spacetime.pairDesc_right]
    exact congrArg (fun f : D ⟶ A => f.down) (pairDesc_right a b)

end Wormholes.Spatial.Germ.RegionWithBundle
