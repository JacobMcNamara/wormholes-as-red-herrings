module

public import Wormholes.SourceGermSpan
public import Wormholes.SourceGermInjective

/-!
# Restriction of both boundary identifications

Over a smooth gluing diagram the base maps on the overlap have
specified factorizations. Cartesianity lifts those factorizations to
𝓧-preserving local diffeomorphisms. The resulting embeddings restrict to the prescribed common boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}

def trim (p : S ⟶ X) {W : Opens S.ambient.base.space} {U : Opens X.ambient.base.space}
    (l : S.ambient.base.openPart W ⟶ X.ambient.base.openPart U)
    (e : l ≫ X.ambient.base.incl U = S.ambient.base.incl W ≫ p.arrow.base) :
    S.patch W ⟶ X.patch U := by
  let h := factor_base ((S.incl W).arrow ≫ p.arrow) (X.incl U).arrow l e
  refine ⟨h.choose,?_⟩
  intro x hx
  change (h.choose ≫ (X.incl U).arrow).base x ∈ X.carrier
  rw [h.choose_spec.1.2]
  exact p.valid hx

theorem trim_base (p : S ⟶ X) {W : Opens S.ambient.base.space} {U : Opens X.ambient.base.space}
    (l : S.ambient.base.openPart W ⟶ X.ambient.base.openPart U)
    (e : l ≫ X.ambient.base.incl U = S.ambient.base.incl W ≫ p.arrow.base) :
    (trim p l e).arrow.base = l :=
  (factor_base ((S.incl W).arrow ≫ p.arrow) (X.incl U).arrow l e).choose_spec.1.1

theorem trim_incl (p : S ⟶ X) {W : Opens S.ambient.base.space} {U : Opens X.ambient.base.space}
    (l : S.ambient.base.openPart W ⟶ X.ambient.base.openPart U)
    (e : l ≫ X.ambient.base.incl U = S.ambient.base.incl W ≫ p.arrow.base) :
    trim p l e ≫ X.incl U = S.incl W ≫ p :=
  hom_ext (factor_base ((S.incl W).arrow ≫ p.arrow) (X.incl U).arrow l e).choose_spec.1.2

variable (p : S ⟶ X) (q : S ⟶ Y)
  (a : Spacetime.OpenJoin p.arrow.base q.arrow.base S.carrier X.carrier Y.carrier)

def gluedSubset : Set a.ambient.space :=
  a.leftEmbedding.toFun '' (X.patch a.leftOpen).carrier ∪ a.rightEmbedding.toFun '' (Y.patch a.rightOpen).carrier

theorem gluedSubset_compact (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    IsCompact (gluedSubset p q a) :=
  ((compact_of_shrink _ (X.incl_shrink _ a.left) hx).image a.leftEmbedding.continuous).union
    ((compact_of_shrink _ (Y.incl_shrink _ a.right) hy).image a.rightEmbedding.continuous)

theorem meet_trim
    (hm : ∀ z, p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ S.carrier) :
    (a.leftRestriction ≫ a.leftEmbedding).toFun '' (S.patch a.commonOpen).carrier =
      a.leftEmbedding.toFun '' (X.patch a.leftOpen).carrier ∩ a.rightEmbedding.toFun ''
        (Y.patch a.rightOpen).carrier := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hl := (trim p a.leftRestriction a.l_eq).valid hz
    have hr := (trim q a.rightRestriction a.r_eq).valid hz
    rw [trim_base] at hl hr
    exact ⟨⟨_,hl,rfl⟩,⟨_,hr,congrArg (fun f => f.toFun z) a.commute.symm⟩⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
    obtain ⟨z,rfl,rfl⟩ := a.meet _ _ e.symm
    refine ⟨z,hm z.val ?_ ?_,rfl⟩
    · change (S.ambient.base.incl a.commonOpen ≫ p.arrow.base) z ∈ _
      rw [← a.l_eq]
      exact hx
    · change (S.ambient.base.incl a.commonOpen ≫ q.arrow.base) z ∈ _
      rw [← a.r_eq]
      exact hy

theorem glue_restrict
    (hp : Function.Injective p.arrow.base.toFun)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hm : ∀ z, p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ S.carrier) :
    ∃ (z : sources.XStructure a.ambient) (i : X.patch a.leftOpen ⟶ onSet (sources.withStructure _ z)
      (gluedSubset p q a))
      (j : Y.patch a.rightOpen ⟶ onSet (sources.withStructure _ z) (gluedSubset p q a)),
      i.arrow.base = a.leftEmbedding ∧ j.arrow.base = a.rightEmbedding ∧
      descentLevel.Square ((germs sources).map (trim p a.leftRestriction a.l_eq))
        ((germs sources).map (trim q a.rightRestriction a.r_eq))
        ((germs sources).map i) ((germs sources).map j) := by
  refine glue_span _ _ a.leftEmbedding a.rightEmbedding a.hi a.hj a.cover ?_ ?_
    (compact_of_shrink _ (X.incl_shrink _ a.left) hx)
    (compact_of_shrink _ (Y.incl_shrink _ a.right) hy) ?_
  · rw [trim_base,trim_base]
    exact a.pullback hp
  · rw [trim_base]
    exact a.leftRestriction_injective hp
  · rw [trim_base]
    exact meet_trim p q a hm

end Wormholes.Source.SmoothStack.GermRep
