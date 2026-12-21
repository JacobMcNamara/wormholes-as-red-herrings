module

public import Wormholes.SourceHermitianIdentities
public import Wormholes.SpatialOutwardTwist
public import Wormholes.SpatialKetDisjointUnion

/-!
# Naturality of θ in the non-unital bordism category (§3.2.1)

`TwistExtends` requires a simultaneous extension at every component
of the boundary. It can be tested on all bordisms out of ∅ by
declaring every boundary outgoing. For arbitrary A and B, twisting
the input of N : A ⟶ B then gives the same bordism as twisting its
output. The converse uses the empty boundary. These are (3.23)–(3.24).

The argument uses θ² = 1 and the inverse-dual formula for θ.
It does not select coherent extensions to the interiors.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v i j
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)

local notation "θ" => Boundary.twist hermitianData.twistIso
local notation "emptyBoundary" => Boundary.empty Component

/-- Test on all preparations ∅ ⟶ B, including disconnected ones. -/
theorem twistExtends_iff_on_states :
    TwistExtends boundaryFunctor hermitianData ↔ ∀ {B : Boundary.{w} Component}
      (x : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) B), relabelOutgoing hermitianData
      (θ B) x = x := by
  rw [← relabelBoundary_twist_iff]
  constructor
  · intro h B x
    obtain ⟨y,rfl⟩ := (prepare (boundaryFunctor := boundaryFunctor) hermitianData B).surjective x
    rw [← prepare_relabelBoundary, h]
  · intro h A x
    apply (prepare hermitianData A).injective
    rw [prepare_relabelBoundary, h]

/-- Naturality on the non-unital category. This equivalence does not
ask for a natural choice of extensions on the interiors. -/
theorem twistExtends_iff_naturality
    (hs : ∀ X, hermitianData.twistIso.hom.app X ≫ hermitianData.twistIso.hom.app X = 𝟙 X) :
    TwistExtends boundaryFunctor hermitianData ↔ ∀ {A B : Boundary.{w} Component}
      (x : BordismIsoClass boundaryFunctor hermitianData A B),
      relabelIncoming hermitianData (θ A) x = relabelOutgoing hermitianData (θ B) x := by
  constructor
  · intro h A B x
    have ht : hermitianData.inverseDualIso (θ A) = θ (hermitianData.dual A) :=
      Boundary.map_twist hermitianData.reverseArrowOfTime hermitianData.twistIso hermitianData.twistIso
        (fun X => Iso.ext (hermitianData.dual_twist_of_inverseDualCompRho X)) A
    have hb : θ B ≫ θ B = 𝟙 B :=
      Boundary.twist_invol hermitianData.twistIso (fun X => Iso.ext (hs X)) B
    apply (relabelOutgoing hermitianData (θ B)).injective
    rw [outgoing_incoming, outgoing_comp, hb, outgoing_id, change, ht, Boundary.paired,
      ← Boundary.twist_pair]
    exact (relabelBoundary_twist_iff hermitianData).mpr h x
  · intro h
    apply (twistExtends_iff_on_states hermitianData).mpr
    intro B x
    have he : θ (emptyBoundary) = 𝟙 (emptyBoundary) := Boundary.twist_empty hermitianData.twistIso
    rw [← h, he, incoming_as_change, change_id]

end Wormholes.Spatial.Germ.Outward
