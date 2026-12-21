module

public import Wormholes.SpatialGluing

/-!
# Gluing the empty manifold along ∅

When ∅ is initial, gluing it to a region with outgoing boundary
∅ leaves that region and all its incoming boundary maps unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
    {A : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component

def InitialEmpty (regionData : Realization boundaryFunctor componentFunctor) (forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor) (z : BordismIsoClass boundaryFunctor hermitianData
    emptyBoundary emptyBoundary) : Prop :=
  ∃ M : E, regionData.Represents forgetArrow z (nil componentFunctor M) (nil componentFunctor M) ∧
    ∀ T : E, Nonempty (M ⟶ T) ∧ Subsingleton (M ⟶ T)

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}

theorem ClosedUnderGluing.empty_compose (h : regionData.ClosedUnderGluing forgetArrow)
    {z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary}
    (hz : regionData.InitialEmpty forgetArrow z) (f : BordismIsoClass boundaryFunctor hermitianData A
      emptyBoundary) : h.compose z f = f := by
  obtain ⟨M, hm, hM⟩ := hz
  obtain ⟨N, a, b, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  have hb : b = nil componentFunctor N := by
    funext k
    exact PEmpty.elim k
  subst b
  obtain ⟨u⟩ := (hM N).1
  let p : BoundaryPushout (nil.{w} componentFunctor N) (nil componentFunctor M) := {
    apex := N
    leftMap := 𝟙 N
    rightMap := u
    match_ends := by rw [post_nil, post_nil]
    universal := by
      intro T v t _
      have : Subsingleton (M ⟶ T) := (hM T).2
      refine ⟨v, ⟨Category.id_comp _, Subsingleton.elim _ _⟩, ?_⟩
      intro k hk
      exact (Category.id_comp k).symm.trans hk.1 }
  have he := (h.isComposite z f).on_cone hf hm p
  change regionData.Represents forgetArrow (h.compose z f) (post componentFunctor a (𝟙 N))
    (post componentFunctor (nil componentFunctor M) u) at he
  rw [post_id, post_nil] at he
  exact he.eq hf

end Wormholes.Spatial.Germ.Outward.Realization
