module

public import Wormholes.SourceHypersurface
public import Wormholes.SourceGermFamilyMap
public import Wormholes.SourceGermInjective

/-!
# The coproduct of component germs is the original germ

The legs are literal restrictions of the subset inside one ambient
𝓧-manifold. The universal property uses all maps of germs of spacetime and
the two side tests agree with the tests on the connected pieces.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Filter Wormholes.Spatial.Germ
open scoped Topology Manifold

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {d : ℕ} {sources : SmoothStack.{u,0,0,v',u'} (𝓡 d) descentLevel}

local notation "germOf" => Functor.obj (germs sources)

namespace Hypersurface
variable (S : Hypersurface sources)

abbrev boundaryComponents (i : S.Components) : CoorientedGermRep sources := (S.slice i).toCoorientedGermRep

def leg (i : S.Components) : germOf (S.boundaryComponents i).germRep ⟶ germOf S.germRep :=
  sub S.germRep.ambient (S.subset i)

theorem point_leg (i : S.Components) (x : (S.boundaryComponents i).germRep.carrier) :
    (point (S.leg i) x).val = x.val :=
  point_sub (M := S.germRep.ambient) (S.subset i) x

theorem legs_cover (x : S.germRep.carrier) :
    ∃ i y, point (S.leg i) y = x :=
  ⟨ConnectedComponents.mk x,⟨x.val,S.contains x⟩,Subtype.ext (S.point_leg _ _)⟩

theorem leg_image (i : S.Components) : spatialImage (S.leg i) = S.piece i := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change (point (S.leg i) x).val ∈ S.piece i
    rw [S.point_leg]
    exact x.property
  · intro h
    exact ⟨⟨z,h⟩,S.point_leg _ _⟩

theorem isIso_sum (boundaryUnion : BoundaryUnion S.boundaryComponents) : IsIso (boundaryUnion.desc S.leg) := by
  apply (isIso_iff_bijective boundaryUnion.apex.compact _).mpr
  constructor
  · apply boundaryUnion.injective_desc _ (fun i => sub_injective (M := S.germRep.ambient) (S.subset i))
    intro i j h
    change Disjoint (spatialImage (S.leg i)) (spatialImage (S.leg j))
    rw [S.leg_image,S.leg_image]
    exact S.separate h
  · intro x
    obtain ⟨i,y,rfl⟩ := S.legs_cover x
    exact ⟨_,boundaryUnion.point_leg_desc S.leg i y⟩

theorem omits_iff {T : sources.GermRep} (f : germOf S.germRep ⟶ germOf T)
    (U : Set S.germRep.ambient.base.space) :
    OmitsSide f U ↔ ∀ i, OmitsSide (S.leg i ≫ f) U := by
  constructor
  · intro h i
    exact h.pre ⟨_,𝟙 _,(shrink sources).id_mem _,enlarge S.germRep.ambient (S.subset i),
      by erw [(germs sources).map_id,Category.id_comp]; rfl,fun _ => Iff.rfl⟩
  · obtain ⟨p,rfl⟩ := Chart.exists_rep (M := S.germRep.ambient) (K := S.germRep.carrier) f
    intro h
    apply OmitsSide.of_eventually _ ((onSet S.germRep.ambient S.germRep.carrier).incl_shrink
      p.dom p.covers) p.leg p.incl_germ
    intro z hz
    let x : S.germRep.carrier := ⟨z.val,hz⟩
    let i := ConnectedComponents.mk x
    let q := p.restrict (S.subset i)
    have k : OmitsSide q.germ U := by
      rw [show q = p.restrict (S.subset i) from rfl,p.restrict_germ]
      exact h i
    exact k.on_rep _ ((S.boundaryComponents i).germRep.incl_shrink q.dom q.covers)
      q.leg q.incl_germ z (S.contains x)

def decomposition : BoundaryUnion S.boundaryComponents where
  apex := S.toCoorientedGermRep
  leg := S.leg
  cover := S.legs_cover
  universal {U} f := by
    let q := family S.boundaryComponents
    let _ := S.isIso_sum q
    refine ⟨inv (q.desc S.leg) ≫ q.desc f,?_,?_⟩
    · intro i
      rw [← q.leg_desc S.leg i,Category.assoc,IsIso.hom_inv_id_assoc,q.leg_desc]
    · intro m hm
      apply (cancel_epi (q.desc S.leg)).mp
      rw [IsIso.hom_inv_id_assoc]
      apply q.ext
      intro i
      rw [← Category.assoc,q.leg_desc,q.leg_desc,hm]
  future f := S.omits_iff f _
  past f := S.omits_iff f _

end Hypersurface
end Wormholes.Source.SmoothStack.GermRep
