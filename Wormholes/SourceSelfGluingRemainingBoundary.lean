module

public import Wormholes.SourceSelfGluingCut
public import Wormholes.SourceGermRemainingBoundary

/-!
# The remaining boundary after gluing

A boundary identification off both ends still omits exactly the same side of its
neighborhood in the 𝓧-manifold. Its image stays on the frontier. The common boundary
becomes interior. These arguments allow any finite number of boundary components to remain after a contraction.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set

namespace SelfGluing

variable {f g : (germs sources).obj D ⟶ (germs sources).obj B}
  {m : (germs sources).obj B ⟶ (germs sources).obj T}

theorem single (h : SelfGluing f g m) {x y : B.carrier}
    (hf : x.val ∉ spatialImage f) (hg : x.val ∉ spatialImage g)
    (e : point m x = point m y) : x = y := by
  rcases h.fibers _ _ e with h'|⟨z,hz,_⟩|⟨z,_,hz⟩
  · exact h'
  · exact (hf ⟨z,congrArg Subtype.val hz⟩).elim
  · exact (hg ⟨z,congrArg Subtype.val hz⟩).elim

theorem exterior (h : SelfGluing f g m)
    (hd : IsCompact D.carrier) (hb : IsCompact B.carrier)
    (hf : Function.Injective (point f)) (e : Disjoint (range (point f)) (range (point g)))
    {a : germOf S ⟶ germOf B} (hs : IsCompact S.carrier)
    (df : Disjoint (spatialImage a) (spatialImage f))
    (dg : Disjoint (spatialImage a) (spatialImage g)) :
    (∀ side, OmitsSide a side → OmitsSide (a ≫ m) side) ∧
    ∀ x, (point a x).val ∈ frontier B.carrier → (point (a ≫ m) x).val ∈ frontier T.carrier := by
  obtain ⟨M,K⟩ := B
  obtain ⟨U,V,hu,hv,rfl,du,dv,dr⟩ := split_off (M := M) (K := K) hd hb
    (spatialImage_compact hs a) f g e dg
  obtain ⟨s,t,hs',ht⟩ := factors du dv
  have h₁ := h.gluedRegions_cut hu hv hd hf du dv hs' ht
  let i := sub M (subset_union_left : U ⊆ U ∪ V)
  let j := sub M (subset_union_right : V ⊆ U ∪ V)
  have au : spatialImage a ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact (show (point a z).val ∈ U ∪ V from (point a z).property).resolve_right
      (disjoint_left.mp dr ⟨z,rfl⟩)
  obtain ⟨b,hb',-⟩ := restrict_target a (subset_union_left : U ⊆ U ∪ V) au
  have ab : b ≫ i = a := hb'
  have eq : b ≫ i ≫ m = a ≫ m := by rw [← Category.assoc,ab]
  have away : Disjoint (spatialImage (a ≫ m)) (spatialImage (j ≫ m)) := by
    apply disjoint_points.mpr
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    rw [point_comp,point_comp] at hy
    have he := h.single (disjoint_left.mp df ⟨x,rfl⟩) (disjoint_left.mp dg ⟨x,rfl⟩) hy.symm
    apply disjoint_left.mp dr (show (point a x).val ∈ spatialImage a from ⟨x,rfl⟩)
    rw [he]
    exact y.property
  constructor
  · intro side hside
    have p := hside.restrict_target _ hb' (subset_refl _) hv dr
    rw [← eq] at away ⊢
    exact p.post hu hv h₁.left h₁.cover away
  · intro x hx
    apply (mem_frontier_iff_notMem_interior (point (a ≫ m) x).property).mpr
    intro hx'
    have hn := disjoint_left.mp away (show (point (a ≫ m) x).val ∈ spatialImage (a ≫ m)
      from ⟨x,rfl⟩)
    rw [← eq,point_comp] at hx' hn
    have he := reflects_interior hu hv h₁.left h₁.cover (point b x) hn hx'
    apply hx.2
    rw [← ab,point_comp]
    exact point_interior i _ he

theorem frontier_preimage (h : SelfGluing f g m) (fill : Fills f g) (ht : IsCompact T.carrier)
    {z : T.ambient.base.space} (hz : z ∈ frontier T.carrier) :
    ∃ x : B.carrier, x.val ∈ frontier B.carrier ∧
      x.val ∉ spatialImage f ∧ x.val ∉ spatialImage g ∧ (point m x).val = z := by
  obtain ⟨x,hx⟩ := h.onto ⟨z,ht.isClosed.frontier_subset hz⟩
  have e : (point m x).val = z := congrArg Subtype.val hx
  have hn : (point m x).val ∉ interior T.carrier := by rw [e]; exact hz.2
  refine ⟨x,(mem_frontier_iff_notMem_interior x.property).mpr
    (fun h => hn (point_interior m x h)),?_,?_,e⟩
  · rintro ⟨y,hy⟩
    have hy' : point f y = x := Subtype.ext hy
    apply hn
    rw [← hy',← point_comp]
    exact fill.interior h.agree y
  · rintro ⟨y,hy⟩
    have hy' : point g y = x := Subtype.ext hy
    apply hn
    rw [← hy',← point_comp,← h.agree]
    exact fill.interior h.agree y

end SelfGluing
end Wormholes.Source.SmoothStack.GermRep
