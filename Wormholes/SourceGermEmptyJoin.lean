module

public import Wormholes.SourceGermGluedRegions
public import Wormholes.SourceGermSum

/-!
# Gluing along ∅

The compact disjoint union is a pushout over any empty subset.
Both legs are injective on points and their images are disjoint.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory CategoryTheory.Limits

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {S X Y : sources.GermRep}
  (f : (germs sources).obj S ⟶ (germs sources).obj X)
  (g : (germs sources).obj S ⟶ (germs sources).obj Y)
  (h : S.carrier = ∅) (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)

include h in
theorem gluedRegions_empty :
    GluedRegions (T := sum X Y) f g (germSumCone hx hy).leftMap (germSumCone hx hy).rightMap := by
  refine ⟨?_,?_,?_,germSumCone_cover hx hy,?_⟩
  · let p := germSumCone hx hy
    have e : f ≫ p.leftMap = g ≫ p.rightMap := (empty_initial S h).hom_ext _ _
    let d (s : PushoutCocone f g) := p.universal s.inl s.inr
    apply DescentLevel.Square.of_isPushout
    exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk e
      (fun s => (d s).choose) (fun s => (d s).choose_spec.1.1)
      (fun s => (d s).choose_spec.1.2) (fun s m l r => (d s).choose_spec.2 m ⟨l,r⟩))
  · intro x y e
    have t := congrArg Subtype.val e
    rw [germSumCone_left, point_map_val, point_map_val, sumLeft_arrow] at t
    exact Subtype.ext (Sum.inl.inj t)
  · intro x y e
    have t := congrArg Subtype.val e
    rw [germSumCone_right, point_map_val, point_map_val, sumRight_arrow] at t
    exact Subtype.ext (Sum.inr.inj t)
  · intro x y e
    have t := congrArg Subtype.val e
    rw [germSumCone_left, germSumCone_right, point_map_val, point_map_val,
      sumLeft_arrow, sumRight_arrow] at t
    change Sum.inl x.val = Sum.inr y.val at t
    cases t

include h hx hy in
theorem hasGluing_empty : HasGluing f g :=
  ⟨sum X Y, sum_compact hx hy, _, _, gluedRegions_empty f g h hx hy⟩

end Wormholes.Source.SmoothStack.GermRep
