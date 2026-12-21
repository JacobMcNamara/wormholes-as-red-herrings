module

public import Wormholes.SpatialKetContractionBoundary
public import Wormholes.SpatialGluingMiddlePair
public import Wormholes.SpatialGluing

/-!
# The cylinder contraction by the universal property of gluing

Compare simultaneous gluing along three components with three
successive gluings of the same four bordisms. The comparison
preserves the inclusions and hence both outer boundary
identifications. The four bordisms are arbitrary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
variable {unionData : Union boundaryFunctor} {f g a c : BordismIsoClass boundaryFunctor hermitianData A A}

/-- Compare all four pieces before passing to their marked classes. -/
theorem IsComposite.straighten (hw : regionData.Unions unionData)
    (hm : ConjugationDisjointUnion hermitianData.bar regionConjugation unionData)
    {z p r s : BordismIsoClass boundaryFunctor hermitianData A A}
    (hz : regionData.IsComposite forgetArrow (adjointBordism (triple unionData g c))
      (relabelOutgoing hermitianData (BordismGluing.reverseThree hermitianData A) (triple unionData f a)) z)
    (hp : regionData.IsComposite forgetArrow f (adjointBordism g) p)
      (hr : regionData.IsComposite forgetArrow p a r) (hs : regionData.IsComposite forgetArrow
      (adjointBordism c) r s) : z = s := by
  obtain ⟨M,a₀,a₁,ha⟩ := regionData.exists_bordismRepresentative forgetArrow a
  obtain ⟨N,u,v,hg⟩ := regionData.exists_bordismRepresentative forgetArrow (adjointBordism g)
  obtain ⟨Q,d,e,hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨S,s₀,s₁,hc⟩ := regionData.exists_bordismRepresentative forgetArrow (adjointBordism c)
  obtain ⟨x,hx⟩ := hw.triple_out (hermitianLaws := hermitianLaws) hf ha
  obtain ⟨y,hy⟩ := hw.triple_in hm hg hc
  obtain ⟨w,hw'⟩ := hz.on_boundaryMaps hx hy
  obtain ⟨i,hi⟩ := hp.on_boundaryMaps hg hf
  obtain ⟨j,hj⟩ := hr.on_boundaryMaps ha hi
  obtain ⟨k,hk⟩ := hs.on_boundaryMaps hj hc
  obtain ⟨α,h₁,_,_,h₄⟩ := (forgetArrow.matching x y w).comparison (ChainCone.iterated i j k)
  change (x.rightMap ≫ w.leftMap) ≫ α.hom = j.leftMap ≫ k.leftMap at h₁
  change (y.rightMap ≫ w.rightMap) ≫ α.hom = k.rightMap at h₄
  refine hw'.iso hk α ?_ ?_
  · exact (post_comp (post componentFunctor a₀ x.rightMap) w.leftMap α.hom).symm.trans
      ((post_comp a₀ x.rightMap (w.leftMap ≫ α.hom)).symm.trans
        ((congrArg (post componentFunctor a₀) ((Category.assoc _ _ _).symm.trans h₁)).trans
          (post_comp a₀ j.leftMap k.leftMap)))
  · exact (post_comp (post componentFunctor s₁ y.rightMap) w.rightMap α.hom).symm.trans
      ((post_comp s₁ y.rightMap (w.rightMap ≫ α.hom)).symm.trans
        (congrArg (post componentFunctor s₁) ((Category.assoc _ _ _).symm.trans h₄)))

theorem ClosedUnderGluing.straighten (h : regionData.ClosedUnderGluing forgetArrow)
    (hw : regionData.Unions unionData)
    (hm : ConjugationDisjointUnion hermitianData.bar regionConjugation unionData) (f g a c :
      BordismIsoClass boundaryFunctor hermitianData A A) :
    h.compose (adjointBordism (triple unionData g c)) (relabelOutgoing hermitianData
      (BordismGluing.reverseThree hermitianData A) (triple unionData f a)) =
      h.compose (adjointBordism c) (h.compose (h.compose f (adjointBordism g)) a) :=
  IsComposite.straighten hw hm (h.isComposite _ _) (h.isComposite _ _) (h.isComposite _ _) (h.isComposite _ _)

end Realization

end Wormholes.Spatial.Germ.Outward
