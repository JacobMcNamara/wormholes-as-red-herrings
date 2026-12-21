module

public import Wormholes.SourceGermChartCollar
public import Wormholes.SourceGermCutFrontier

/-!
# The region left after cutting off a collar
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.Chart

open CategoryTheory Set Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {N : sources.XManifold} {X : sources.GermRep}
  {P : Type*} [TopologicalSpace P] [CompactSpace P]

theorem cut_region (e : N.base.space ≃ₜ ℝ × P) (p : Chart N (e ⁻¹' Cylinder.zero P) X)
    (hi : Function.Injective p.app.base.toFun) {S : Set X.ambient.base.space} {a t : ℝ}
    (hstrip : ∀ x, (e x).1 ∈ Ioo (-a) a → ∃ hx : x ∈ p.dom,
      p.app.base (⟨x,hx⟩ : p.dom) ∉ S ∧
      (p.app.base (⟨x,hx⟩ : p.dom) ∈ X.carrier ↔ (e x).1 ≤ 0))
    (hX : IsCompact X.carrier) (hf : frontier X.carrier = S ∪ spatialImage p.germ)
    (ht : 0 < t) (ha : t < a) :
    ∃ K : Set X.ambient.base.space, IsCompact K ∧
      Disjoint S (p.imageSet (e ⁻¹' (Icc (-t) 0 ×ˢ univ))) ∧
      X.carrier = K ∪ p.imageSet (e ⁻¹' (Icc (-t) 0 ×ˢ univ)) ∧
      K ∩ p.imageSet (e ⁻¹' (Icc (-t) 0 ×ˢ univ)) = p.imageSet (e ⁻¹' ({-t} ×ˢ univ)) ∧
      frontier K = S ∪ p.imageSet (e ⁻¹' ({-t} ×ˢ univ)) ∧
      ∀ x : p.dom, (e x.val).1 ∈ Ioo (-a) a → (p.app.base x ∈ K ↔ (e x.val).1 ≤ -t) := by
  rw [p.spatialImage_germ] at hf
  rcases isEmpty_or_nonempty P with h | hn
  · have he (D : Set N.base.space) : p.imageSet D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x,_,_⟩
      exact isEmptyElim (e x.val).2
    rw [he] at hf
    refine ⟨X.carrier,hX,?_,?_,?_,?_,fun x => isEmptyElim (e x.val).2⟩
    · simp [he]
    · simp [he]
    · simp [he]
    · rw [he]
      exact hf
  obtain ⟨b⟩ := hn
  have h0 : e.symm (0,b) ∈ p.dom := by
    apply p.covers
    rw [mem_preimage,e.apply_symm_apply]
    rfl
  let _ : Nonempty P := ⟨b⟩
  let _ : Nonempty X.ambient.base.space := ⟨p.app.base (⟨_,h0⟩ : p.dom)⟩
  let c := p.collar e hi
  have hs : Ioo (-a) a ×ˢ univ ⊆ c.source := by
    intro z hz
    apply (p.collar_source e hi z).mpr
    exact (hstrip (e.symm z) (by rw [e.apply_symm_apply]; exact hz.1)).choose
  have hk : ∀ s ∈ Ioo (-a) a, ∀ y : P, c (s,y) ∈ X.carrier ↔ s ≤ 0 := by
    intro s h y
    obtain ⟨hx,_,hmem⟩ := hstrip (e.symm (s,y)) (by rw [e.apply_symm_apply]; exact h)
    have eq : c (s,y) = p.app.base (⟨_,hx⟩ : p.dom) := by
      simpa only [e.apply_symm_apply] using p.collar_apply e hi (⟨_,hx⟩ : p.dom)
    rw [eq,hmem,e.apply_symm_apply]
  have hsub : Icc (-t) 0 ⊆ Ioo (-a) a :=
    fun _ h => ⟨(neg_lt_neg ha).trans_le h.1, h.2.trans_lt (ht.trans ha)⟩
  have hu : e ⁻¹' (Icc (-t) 0 ×ˢ univ) ⊆ p.dom :=
    fun x hx => (hstrip x (hsub hx.1)).choose
  have hb : collarBand c t = p.imageSet (e ⁻¹' (Icc (-t) 0 ×ˢ univ)) :=
    p.collar_image e hi hu
  have he : collarCutSlice c t = p.imageSet (e ⁻¹' ({-t} ×ˢ univ)) :=
    p.collar_image e hi (by
      intro x hx
      apply hu
      have hx' : (e x).1 = -t := hx.1
      exact ⟨⟨hx'.ge,hx'.trans_le (neg_neg_of_pos ht).le⟩,mem_univ _⟩)
  have hw : c '' ({0} ×ˢ univ) = p.imageSet (e ⁻¹' Cylinder.zero P) := by
    rw [← p.collar_image e hi p.covers]
    exact congrArg (Set.image c) (show ({0} ×ˢ univ) = Cylinder.zero P by
      ext x
      simp [Cylinder.zero])
  have hd : Disjoint S (collarBand c t) := by
    rw [hb]
    apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    exact (hstrip x.val (hsub hx.1)).choose_spec.1 h
  rw [← hw] at hf
  rw [← hb,← he]
  refine ⟨collarCut X.carrier c a t, isCompact_collarCut hX hs ha, hd,
    (collarCut_union_band hk ht ha).symm, collarCut_inter_band hk hs ht ha,
    frontier_collarCut hX hf hs hk hd ht ha, ?_⟩
  intro x hx
  rw [← p.collar_apply e hi x]
  exact mem_collarCut_iff hk hs ht ha hx (e x.val).2

end Wormholes.Source.SmoothStack.GermRep.Chart
