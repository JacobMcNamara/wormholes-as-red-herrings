module

public import Wormholes.SourceGermSide
public import Wormholes.SourceGermSplit
public import Wormholes.SourceGermInjective
public import Wormholes.GermCollarWidth
public import Wormholes.GermCylinder

/-!
# Embedding a collar at an outgoing boundary
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Filter Set Wormholes.Spatial.Germ
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

namespace Chart

variable {N : sources.XManifold} {W : Set N.base.space} {X : sources.GermRep}

theorem exists_embedding (hW : IsCompact W) (f : germOf (onSet N W) ⟶ germOf X)
    (hf : Function.Injective (point f)) :
    ∃ p : Chart N W X, p.germ = f ∧ Function.Injective p.app.base.toFun := by
  obtain ⟨T,s,hs,g,hg,e⟩ := embedding_representative hW f hf
  obtain ⟨U,hu,k,hk⟩ := shrink_refine s hs
  let p : Chart N W X := ⟨U,hu,(k ≫ g).arrow,fun _ h => (k ≫ g).valid h⟩
  have h : (germFunctor).map ((onSet N W).incl p.dom) ≫ f = (germFunctor).map p.leg := by
    change (germFunctor).map ((onSet N W).incl U) ≫ f = (germFunctor).map (k ≫ g)
    rw [← hk, Functor.map_comp, Category.assoc, e, Functor.map_comp]
  let _ := shrink_iso _ ((onSet N W).incl_shrink p.dom p.covers)
  refine ⟨p,(cancel_epi ((germFunctor).map ((onSet N W).incl p.dom))).mp
    (p.incl_germ.trans h.symm),?_⟩
  intro x y he
  have eq : k.arrow.base x = k.arrow.base y := hg he
  apply Subtype.ext
  change ((onSet N W).incl U).arrow.base x = ((onSet N W).incl U).arrow.base y
  rw [← hk]
  exact congrArg s.arrow.base.toFun eq

variable (p : Chart N W X)

theorem app_mem_image (x : p.dom) (hx : x.val ∈ W) :
    p.app.base x ∈ spatialImage p.germ :=
  ⟨⟨x.val,hx⟩,congrArg Subtype.val (point_of_rep p.germ _ _ p.incl_germ ⟨x,hx⟩)⟩

theorem omits_eventually {side : Set N.base.space} (ho : OmitsSide p.germ side)
    {S : Set X.ambient.base.space} (hS : IsClosed S) (hd : Disjoint S (spatialImage p.germ))
    (x : N.base.space) (hx : x ∈ W) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ p.dom, p.app.base (⟨y,hy⟩ : p.dom) ∉ S ∧
      (p.app.base (⟨y,hy⟩ : p.dom) ∈ X.carrier ↔ y ∉ side) := by
  let z : p.dom := ⟨x,p.covers hx⟩
  have h : p.app.base z ∈ Sᶜ :=
    fun hz => disjoint_left.mp hd hz (p.app_mem_image z hx)
  have he : ∀ᶠ w in 𝓝 z, p.app.base w ∈ X.carrier ↔ w.val ∉ side :=
    ho.on_rep _ ((onSet N W).incl_shrink p.dom p.covers) p.leg p.incl_germ z hx
  have ha : ∀ᶠ w in 𝓝 z, p.app.base w ∉ S :=
    (p.app.base.continuous.tendsto z) (hS.isOpen_compl.mem_nhds h)
  rw [show 𝓝 x = Filter.map (Subtype.val : p.dom → N.base.space) (𝓝 z) from
    (p.dom.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z).symm, eventually_map]
  filter_upwards [ha,he] with y hy ey using ⟨y.property,hy,ey⟩

end Chart

theorem cut_chart (N : sources.XManifold) {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (e : N.base.space ≃ₜ ℝ × B) {X : sources.GermRep}
    (f : germOf (onSet N (e ⁻¹' Cylinder.zero B)) ⟶ germOf X)
    (hf : Function.Injective (point f)) (ho : OmitsSide f (e ⁻¹' (Cylinder.sides B).future))
    {S : Set X.ambient.base.space} (hS : IsCompact S) (hd : Disjoint S (spatialImage f)) :
    ∃ p : Chart N (e ⁻¹' Cylinder.zero B) X, p.germ = f ∧ Function.Injective p.app.base.toFun ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x, (e x).1 ∈ Ioo (-a) a → ∃ hx : x ∈ p.dom,
        p.app.base (⟨x,hx⟩ : p.dom) ∉ S ∧
        (p.app.base (⟨x,hx⟩ : p.dom) ∈ X.carrier ↔ (e x).1 ≤ 0) := by
  have hw : IsCompact (e ⁻¹' Cylinder.zero B) :=
    e.isCompact_preimage.mpr (Cylinder.isCompact_zero B)
  obtain ⟨p,rfl,hp⟩ := Chart.exists_embedding hw f hf
  refine ⟨p,rfl,hp,?_⟩
  let good (x : N.base.space) := ∃ hx : x ∈ p.dom, p.app.base (⟨x,hx⟩ : p.dom) ∉ S ∧
    (p.app.base (⟨x,hx⟩ : p.dom) ∈ X.carrier ↔ (e x).1 ≤ 0)
  have h : ∀ b : B, ∀ᶠ z in 𝓝 ((0 : ℝ),b), good (e.symm z) := by
    intro b
    have h0 : e.symm (0,b) ∈ e ⁻¹' Cylinder.zero B := by
      rw [mem_preimage, e.apply_symm_apply]
      rfl
    apply (e.symm.continuous.tendsto (0,b)).eventually
    filter_upwards [p.omits_eventually ho hS.isClosed hd _ h0] with x hx
    obtain ⟨hx,ha,he⟩ := hx
    exact ⟨hx,ha,he.trans (show ¬0 < (e x).1 ↔ (e x).1 ≤ 0 from not_lt)⟩
  obtain ⟨a,ha,hstrip⟩ := uniform_strip h
  refine ⟨a,ha,fun x hx => ?_⟩
  have h' : good (e.symm (e x)) := hstrip (e x).1 hx (e x).2
  rwa [e.symm_apply_apply] at h'

end Wormholes.Source.SmoothStack.GermRep
