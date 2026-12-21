module

public import Wormholes.SourceTraceComponentsCharts
public import Wormholes.SourceClosedUnion

/-!
# Finite unions of charted families

Varying the summands at the same time still gives a family of charts,
with empty overlaps between different summands. No continuity of the
monoid operation on all closed bordisms is required.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.EnrichedXLocalDiffeomorphTopology

open CategoryTheory Filter Set GermRep
open scoped Topology ContDiff

universe u v h u' v'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {mapTopology : sources.EnrichedXLocalDiffeomorphTopology}
    {k : ℕ∞} {S : Set ℝ}
  {X Y : sources.XManifold} {B C : S → sources.XManifold} {p : ∀ s, X ⟶ B s} {q : ∀ s, Y ⟶ B s}

theorem Overlap.post (h : mapTopology.Overlap k p q) (r : ∀ s, B s ⟶ C s)
    (hr : ∀ s, Function.Injective (r s).base.toFun) :
    mapTopology.Overlap k (fun s => p s ≫ r s) (fun s => q s ≫ r s) := by
  constructor
  · have e (s : S) (x : X.base.space) (y : Y.base.space) :
        (p s ≫ r s).base x = (q s ≫ r s).base y ↔ (p s).base x = (q s).base y :=
      (hr s).eq_iff
    simpa only [e] using h.closed
  · intro t x y e
    obtain ⟨U,hU,f,hf,he,hg⟩ := h.graph t x y (hr t e)
    refine ⟨U,hU,f,hf,?_,?_⟩
    · filter_upwards [he] with s hs
      rw [← Category.assoc,hs,Category.assoc]
    · filter_upwards [hg] with z hz
      exact fun e => hz (hr z.1 e)

theorem Overlap.of_disjoint (hd : ∀ s x y, (p s).base x ≠ (q s).base y) :
    mapTopology.Overlap k p q := by
  constructor
  · have e : {z : S × X.base.space × Y.base.space |
        (p z.1).base z.2.1 = (q z.1).base z.2.2} = ∅ :=
      eq_empty_of_forall_notMem fun z => hd z.1 z.2.1 z.2.2
    rw [e]
    exact isClosed_empty
  · exact fun t x y e => (hd t x y e).elim

def Charts.sum (c : mapTopology.Charts k B) (d : mapTopology.Charts k C) :
    mapTopology.Charts k (fun s => (sumCone (B s) (C s)).apex) := by
  let X := Sum.elim c.chartDomain d.chartDomain
  let l (s : S) := (sumCone (B s) (C s)).leftMap
  let r (s : S) := (sumCone (B s) (C s)).rightMap
  let p : ∀ i s, X i ⟶ (sumCone (B s) (C s)).apex :=
    Sum.rec (fun i s => c.chart i s ≫ l s) (fun j s => d.chart j s ≫ r s)
  refine ⟨c.Index ⊕ d.Index,X,p,?_,?_⟩
  · intro t
    obtain ⟨K,hK,hc⟩ := c.core t
    obtain ⟨L,hL,hd⟩ := d.core t
    refine ⟨Sum.rec K L, Sum.rec hK hL,?_⟩
    filter_upwards [hc,hd] with s a b
    intro z
    rcases sumCone_cover (B s) (C s) z with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨i,x,hx,rfl⟩ := a x
      exact ⟨Sum.inl i,x,hx,rfl⟩
    · obtain ⟨j,y,hy,rfl⟩ := b y
      exact ⟨Sum.inr j,y,hy,rfl⟩
  · rintro (i|i) (j|j)
    · exact (c.overlap i j).post l (fun _ _ _ e => Sum.inl.inj e)
    · exact Overlap.of_disjoint fun _ _ _ => Sum.inl_ne_inr
    · exact Overlap.of_disjoint fun _ _ _ e => Sum.inl_ne_inr e.symm
    · exact (d.overlap i j).post r (fun _ _ _ e => Sum.inr.inj e)

theorem Charted.mul {d e : S → sources.ClosedIsoClass} (hd : mapTopology.Charted k d)
    (he : mapTopology.Charted k e) :
    mapTopology.Charted k (fun s => d s * e s) := by
  obtain ⟨m,c,hm⟩ := hd
  obtain ⟨n,b,hn⟩ := he
  refine ⟨fun s => sources.sumPresentation (m s) (n s),c.sum b,?_⟩
  intro s
  exact (sources.classOf_mul (m s) (n s)).symm.trans (congrArg₂ (· * ·) (hm s) (hn s))

theorem charted_prod {ι : Type*} (D : ι → S → sources.ClosedIsoClass) (s : Finset ι)
    (h : ∀ i ∈ s, mapTopology.Charted k (D i)) : mapTopology.Charted k (fun t => ∏ i ∈ s, D i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact charted_const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Wormholes.Source.SmoothStack.EnrichedXLocalDiffeomorphTopology
