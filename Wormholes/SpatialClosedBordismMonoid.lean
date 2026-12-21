module

public import Wormholes.SpatialGluingEmpty
public import Wormholes.SpatialGluingAssociativity
public import Wormholes.SpatialSupertraceComposition

/-!
# Closed bordisms form a commutative monoid

Composition along ∅ has the universal property of disjoint union.
The empty manifold gives the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor} (h : regionData.ClosedUnderGluing forgetArrow)

local notation "emptyBoundary" => Boundary.empty Component

private theorem closed_boundaryMaps (f : BordismIsoClass boundaryFunctor hermitianData emptyBoundary
    emptyBoundary) :
    ∃ M : E, regionData.Represents forgetArrow f (nil componentFunctor M) (nil componentFunctor M) := by
  obtain ⟨M, a, b, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  have hn (x : ComponentMaps componentFunctor (Boundary.empty.{w} Component) M) : x =
    nil componentFunctor M := by
    funext k
    exact PEmpty.elim k
  exact ⟨M, by rwa [hn a, hn b] at hf⟩

theorem closed_comm (f g : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) :
    h.compose f g = h.compose g f := by
  obtain ⟨M, hf⟩ := closed_boundaryMaps (regionData := regionData) (forgetArrow := forgetArrow) f
  obtain ⟨N, hg⟩ := closed_boundaryMaps (regionData := regionData) (forgetArrow := forgetArrow) g
  obtain ⟨p, hp⟩ := (h.isComposite f g).on_boundaryMaps hg hf
  have hq := (h.isComposite g f).on_cone hf hg p.flip
  rw [post_nil, post_nil] at hp hq
  exact hp.eq hq

variable {z : BordismIsoClass boundaryFunctor hermitianData (Boundary.empty Component)
  (Boundary.empty Component)} (hz : regionData.InitialEmpty forgetArrow z)

@[instance_reducible] def closedMonoid : CommMonoid (BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) where
  one := z
  mul := h.compose
  mul_assoc := h.assoc
  mul_comm := h.closed_comm
  one_mul := h.empty_compose hz
  mul_one f := (h.closed_comm f z).trans (h.empty_compose hz f)

theorem closedMonoid_one :
    letI := h.closedMonoid hz
    (1 : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) = z := rfl

theorem closedMonoid_mul (f g : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) :
    letI := h.closedMonoid hz
    f * g = h.compose f g := rfl

end Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing
