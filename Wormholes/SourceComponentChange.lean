module

public import Wormholes.SourceComponentFamily
public import Wormholes.SourceGermImage
public import Wormholes.SpatialBoundaryMap

/-!
# All changes of a disconnected spatial germ

An isomorphism of the whole germ permutes the connected components.
Restriction to a component is uniquely determined over the target.
The converse pastes along the disjoint decomposition of the subset.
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
open Wormholes.Spatial

variable (S T : Hypersurface sources)

/-- An 𝓧-isomorphism of whole spatial manifolds, before specifying
Hermitian structures. It preserves the arrow of time on every component. -/
structure XIso (S T : Hypersurface sources) where
  iso : germOf S.germRep ≅ germOf T.germRep
  future : CarriesSide iso.hom S.sides.future T.sides.future
  past : CarriesSide iso.hom S.sides.past T.sides.past

theorem leg_carries (i : S.Components) (U : Set S.germRep.ambient.base.space) :
    CarriesSide (S.leg i) U U :=
  ⟨_,𝟙 _,(shrink sources).id_mem _,enlarge S.germRep.ambient (S.subset i),
    by erw [(germs sources).map_id,Category.id_comp]; rfl,fun _ => Iff.rfl⟩

theorem carries_iff (f : germOf S.germRep ⟶ germOf T.germRep)
    (U : Set S.germRep.ambient.base.space) (V : Set T.germRep.ambient.base.space) :
    CarriesSide f U V ↔ ∀ i, CarriesSide (S.leg i ≫ f) U V := by
  constructor
  · exact fun h i => (S.leg_carries i U).comp h
  · obtain ⟨p,rfl⟩ := Chart.exists_rep (M := S.germRep.ambient) (K := S.germRep.carrier) f
    intro h
    apply CarriesSide.of_eventually _ ((onSet S.germRep.ambient S.germRep.carrier).incl_shrink
      p.dom p.covers) p.leg p.incl_germ
    intro z hz
    let x : S.germRep.carrier := ⟨z.val,hz⟩
    let i := ConnectedComponents.mk x
    let q := p.restrict (S.subset i)
    have k : CarriesSide q.germ U V := by
      rw [show q = p.restrict (S.subset i) from rfl,p.restrict_germ]
      exact h i
    exact k.on_rep _ ((S.boundaryComponents i).germRep.incl_shrink q.dom q.covers)
      q.leg q.incl_germ z (S.contains x)

def componentBoundary : Boundary.{u} (Slice sources (halfSpace d)) := ⟨S.Components,S.slice⟩

theorem piece_inj : Function.Injective S.piece := by
  intro i j h
  by_contra n
  obtain ⟨x,hx⟩ := (S.connected_piece i).nonempty
  exact disjoint_left.mp (S.separate n) hx (h ▸ hx)

namespace XIso

variable {S T} (a : S.XIso T)

theorem ext {a b : S.XIso T} (h : a.iso.hom = b.iso.hom) : a = b := by
  have k := Iso.ext h
  cases a
  cases b
  congr

def permutation : S.Components ≃ T.Components :=
  Quotient.congr (homeomorph a.iso).toEquiv (by
    intro x y
    change connectedComponent x = connectedComponent y ↔
      connectedComponent (homeomorph a.iso x) = connectedComponent (homeomorph a.iso y)
    rw [← ConnectedComponents.coe_eq_coe,← ConnectedComponents.coe_eq_coe,
      ConnectedComponents.coe_eq_coe',ConnectedComponents.coe_eq_coe']
    constructor
    · exact fun h => (homeomorph a.iso).continuous.mapsTo_connectedComponent y h
    · intro h
      simpa only [Homeomorph.symm_apply_apply] using
        (homeomorph a.iso).symm.continuous.mapsTo_connectedComponent _ h)

theorem permutation_apply (x : S.germRep.carrier) :
    a.permutation (ConnectedComponents.mk x) = ConnectedComponents.mk (point a.iso.hom x) := rfl

theorem image (i : S.Components) :
    spatialImage (S.leg i ≫ a.iso.hom) = T.piece (a.permutation i) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    apply (T.mem_piece _ _).mpr
    rw [point_comp,← a.permutation_apply]
    apply congrArg
    apply (S.mem_piece i _).mp
    rw [S.point_leg]
    exact x.property
  · intro hz
    let y : T.germRep.carrier := ⟨z,T.subset _ hz⟩
    obtain ⟨x,h⟩ := (homeomorph a.iso).surjective y
    have k : x.val ∈ S.piece i := by
      apply (S.mem_piece _ _).mpr
      apply a.permutation.injective
      rw [a.permutation_apply,← homeomorph_apply,h]
      exact (T.mem_piece _ y).mp hz
    let u : (S.boundaryComponents i).germRep.carrier := ⟨x.val,k⟩
    have e : point (S.leg i) u = x := Subtype.ext (S.point_leg i u)
    refine ⟨u,?_⟩
    change (point (S.leg i ≫ a.iso.hom) u).val = z
    rw [point_comp,e,← homeomorph_apply,h]

local notation "forgetArrow" => Slice.forget sources (halfSpace d)

theorem restricted (i : S.Components) :
    ∃! e : S.slice i ≅ T.slice (a.permutation i),
      (forgetArrow).map e.hom ≫ T.leg (a.permutation i) = S.leg i ≫ a.iso.hom := by
  have hi : Function.Injective (point (S.leg i ≫ a.iso.hom)) := by
    intro x y h
    rw [point_comp,point_comp] at h
    exact sub_injective (M := S.germRep.ambient) (S.subset i) ((homeomorph a.iso).injective h)
  obtain ⟨e,he,_⟩ := image_iso (M := T.germRep.ambient) (S.leg i ≫ a.iso.hom)
    (T.subset _) (S.boundaryComponents i).compact hi (a.image i)
  change e.hom ≫ T.leg (a.permutation i) = _ at he
  let f : S.slice i ⟶ T.slice (a.permutation i) := {
    iso := e
    future := by
      apply (T.leg_carries _ T.sides.future).cancel_right
      erw [he]
      exact (S.leg_carries _ _).comp a.future
    past := by
      apply (T.leg_carries _ T.sides.past).cancel_right
      erw [he]
      exact (S.leg_carries _ _).comp a.past }
  refine ⟨asIso f,he,fun u hu => Iso.ext ?_⟩
  have : Mono (T.leg (a.permutation i)) := sub_mono (T.subset _)
  exact (forgetArrow).map_injective ((cancel_mono (T.leg _)).mp (hu.trans he.symm))

def relabel : S.componentBoundary ⟶ T.componentBoundary :=
  ⟨a.permutation,fun i => (a.restricted i).choose⟩

theorem relabel_spec (i : S.Components) :
    (forgetArrow).map (a.relabel.onPiece i).hom ≫ T.leg (a.relabel.indexEquiv i) = S.leg i ≫ a.iso.hom :=
  (a.restricted i).choose_spec.1

end XIso
end Hypersurface
end Wormholes.Source.SmoothStack.GermRep
