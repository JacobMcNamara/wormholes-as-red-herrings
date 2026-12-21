module

public import Wormholes.SpatialClosedBordisms

/-!
# Multiplication of closed bordisms is disjoint union

The pushout over the empty family of boundary components is a
coproduct of the two regions.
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

private theorem closed_boundaryMaps_of_iso {X : RegionIndex} {M : E} (p : closedBoundary hermitianData ⟶
    boundaryFunctor.obj X)
    (i : regionData.region.obj X ≅ M) :
    regionData.Represents forgetArrow (A := emptyBoundary) (B := emptyBoundary) (present X p)
      (nil componentFunctor M) (nil componentFunctor M) := by
  refine ⟨X, p, i, rfl, ?_⟩
  funext k
  rcases k with l | l <;> exact PEmpty.elim l

theorem ClosedUnderGluing.closed_pair_iff (h : regionData.ClosedUnderGluing forgetArrow)
    (hu : regionData.Unions unionData)
    {X Y Z : RegionIndex} (p : closedBoundary hermitianData ⟶ boundaryFunctor.obj X)
      (q : closedBoundary hermitianData ⟶ boundaryFunctor.obj Y) (r : closedBoundary hermitianData ⟶
      boundaryFunctor.obj Z) :
    present Z r = h.compose (A := emptyBoundary) (B := emptyBoundary) (X := emptyBoundary) (present X p)
      (present Y q) ↔
      Nonempty (Z ⟶ unionData.join X Y) := by
  obtain ⟨t, i, _⟩ := hu X Y
  let c : closedBoundary hermitianData ⟶ boundaryFunctor.obj (unionData.join X Y) :=
    Boundary.unitL (closedBoundary hermitianData) ≫
      Boundary.paired (Boundary.appendEmpty (dual_empty hermitianData) emptyBoundary ≫ p) q ≫
        unionData.compare X Y
  let s : BoundaryPushout (nil.{w} componentFunctor (regionData.region.obj Y))
    (nil componentFunctor (regionData.region.obj X)) := {
    apex := t.apex
    leftMap := t.rightMap
    rightMap := t.leftMap
    match_ends := by rw [post_nil, post_nil]
    universal := by
      intro T u v _
      obtain ⟨k, ⟨kl, kr⟩, hk⟩ := t.universal v u
      exact ⟨k, ⟨kr, kl⟩, fun z hz => hk z ⟨hz.2, hz.1⟩⟩ }
  have hx := closed_boundaryMaps_of_iso (regionData := regionData) (forgetArrow := forgetArrow) p (Iso.refl _)
  have hy := closed_boundaryMaps_of_iso (regionData := regionData) (forgetArrow := forgetArrow) q (Iso.refl _)
  have hm := (h.isComposite _ _).on_cone hy hx s
  rw [post_nil, post_nil] at hm
  rw [hm.eq (closed_boundaryMaps_of_iso c i)]
  exact closed_present_iff r c

end Wormholes.Spatial.Germ.Outward.Realization
