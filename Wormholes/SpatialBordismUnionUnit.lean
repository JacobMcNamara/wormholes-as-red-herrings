module

public import Wormholes.SpatialGluingEmpty
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialOutwardUnit

/-!
# Disjoint union with the empty manifold

When the empty region is initial, the inclusion of M in ∅ ⊔ M
is invertible. Restricting it to the boundary gives the inverse
left unit isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor} {unionData : Union boundaryFunctor}

local notation "emptyBoundary" => Boundary.empty Component

private theorem prepare_empty {M : E} {z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary
    emptyBoundary}
    (hz : regionData.Represents forgetArrow z (nil componentFunctor M) (nil componentFunctor M)) :
    regionData.RepresentsOutgoing ((prepare hermitianData emptyBoundary).symm z) (nil componentFunctor M) := by
  let u := Boundary.appendEmpty (dual_empty hermitianData) (Boundary.empty.{w} Component)
  have he : (prepare hermitianData emptyBoundary).symm z = relabelBoundary (inv u) z := by
    apply (prepare hermitianData emptyBoundary).injective
    rw [Equiv.apply_symm_apply]
    change z = relabelBoundary u (relabelBoundary (inv u) z)
    rw [relabelBoundary_comp, IsIso.inv_hom_id, relabelBoundary_id]
  rw [he]
  refine RepresentsOutgoing.relabelBoundary hz (inv u) _ ?_
  funext k
  rcases k with i | i <;> exact PEmpty.elim i

theorem Unions.unitLeft (hu : regionData.Unions unionData) {z : BordismIsoClass boundaryFunctor hermitianData
    emptyBoundary emptyBoundary} (hz : regionData.InitialEmpty forgetArrow z) :
    unionData.UnitLeft hermitianData z := by
  intro A x
  obtain ⟨M, hm, hM⟩ := hz
  obtain ⟨N, a, hx⟩ := regionData.exists_outgoingRepresentative x
  obtain ⟨p, hp⟩ := hu.pair (prepare_empty hm) hx
  obtain ⟨u⟩ := (hM N).1
  obtain ⟨r, ⟨_, hr⟩, _⟩ := p.universal u (𝟙 N)
  have hk : r ≫ p.rightMap = 𝟙 p.apex := by
    apply p.ext
    · have : Subsingleton (M ⟶ p.apex) := (hM p.apex).2
      exact Subsingleton.elim _ _
    · rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  have hi := hx.transport (show N ≅ p.apex from ⟨p.rightMap, r, hr, hk⟩)
  rw [post_nil] at hp
  exact (hi.relabelBoundary (Boundary.unitL A) _ (pull_unitL componentFunctor A _)).eq hp

end Wormholes.Spatial.Germ.Outward.Realization
