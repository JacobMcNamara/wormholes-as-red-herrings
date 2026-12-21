module

public import Wormholes.SourceGermFamilyBase
public import Wormholes.SourceGermSumSides

/-!
# A disjoint union of finitely many cooriented germs of spacetime
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {ι κ : Type w}

local notation "germOf" => Functor.obj (germs sources)

namespace BoundaryUnion

def reindex (D : κ → CoorientedGermRep sources) (e : ι ≃ κ) (boundaryUnion : BoundaryUnion (D ∘ e)) :
    BoundaryUnion D := by
  let B (j : κ) := germOf (D j).germRep
  let l (j : κ) : germOf (D j).germRep ⟶ germOf boundaryUnion.apex.germRep :=
    eqToHom (congrArg B (e.apply_symm_apply j).symm) ≫ boundaryUnion.leg (e.symm j)
  have hl (i : ι) : l (e i) = boundaryUnion.leg i := by
    have h (j : ι) (he : i = j) :
        eqToHom (congrArg (B ∘ e) he) ≫ boundaryUnion.leg j = boundaryUnion.leg i := by
      subst j
      rw [eqToHom_refl, Category.id_comp]
    exact h _ (e.symm_apply_apply i).symm
  refine ⟨boundaryUnion.apex,l,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i,y,hy⟩ := boundaryUnion.cover x
    exact ⟨e i,y,by rw [hl]; exact hy⟩
  · intro T f
    obtain ⟨m,hm,hu⟩ := boundaryUnion.universal fun i => f (e i)
    refine ⟨m,?_,fun g hg => hu g (fun i => ?_)⟩
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [hl]
      exact hm i
    · rw [← hl]
      exact hg (e i)
  · intro T f
    rw [boundaryUnion.future]
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [hl]
      exact h i
    · intro h i
      rw [← hl]
      exact h (e i)
  · intro T f
    rw [boundaryUnion.past]
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [hl]
      exact h i
    · intro h i
      rw [← hl]
      exact h (e i)

def ofOption (D : Option ι → CoorientedGermRep sources) (boundaryUnion : BoundaryUnion (fun i => D (some i))) :
    BoundaryUnion D := by
  let p := germSumCone (D none).compact boundaryUnion.apex.compact
  let B : CoorientedGermRep sources := ⟨sum (D none).germRep boundaryUnion.apex.germRep,
    sum_compact (D none).compact boundaryUnion.apex.compact, sumSides (D none).sides boundaryUnion.apex.sides⟩
  let l : ∀ j : Option ι, germOf (D j).germRep ⟶ germOf B.germRep
    | none => p.leftMap
    | some i => boundaryUnion.leg i ≫ p.rightMap
  refine ⟨B,l,?_,?_,?_,?_⟩
  · intro x
    rcases germSumCone_cover (D none).compact boundaryUnion.apex.compact x with ⟨y,hy⟩ | ⟨y,hy⟩
    · exact ⟨none,y,hy⟩
    obtain ⟨i,z,hz⟩ := boundaryUnion.cover y
    refine ⟨some i,z,?_⟩
    exact (point_comp (Z := B.germRep) (boundaryUnion.leg i) p.rightMap z).trans
      ((congrArg (point (Y := B.germRep) p.rightMap) hz).trans hy)
  · intro T f
    obtain ⟨m,hm,_⟩ := boundaryUnion.universal fun i => f (some i)
    obtain ⟨n,⟨hn,hn'⟩,_⟩ := p.universal (f none) m
    refine ⟨n,?_,?_⟩
    · rintro (_|i)
      · exact hn
      · change (boundaryUnion.leg i ≫ p.rightMap) ≫ n = _
        rw [Category.assoc,hn',hm]
    · intro g hg
      apply p.ext
      · exact (hg none).trans hn.symm
      · apply boundaryUnion.ext
        intro i
        erw [hn',hm,← Category.assoc]
        exact hg (some i)
  · intro T f
    have hu := omitsSide_sum_future (D none).sides boundaryUnion.apex.sides f
    erw [← germSumCone_left (D none).compact boundaryUnion.apex.compact,
      ← germSumCone_right (D none).compact boundaryUnion.apex.compact,boundaryUnion.future] at hu
    refine hu.trans ⟨?_,?_⟩
    · rintro ⟨h,k⟩ (_|i)
      · exact h
      · change OmitsSide ((boundaryUnion.leg i ≫ p.rightMap) ≫ f) _
        erw [Category.assoc]
        exact k i
    · intro h
      refine ⟨h none,fun i => ?_⟩
      erw [← Category.assoc]
      exact h (some i)
  · intro T f
    have hu := omitsSide_sum_past (D none).sides boundaryUnion.apex.sides f
    erw [← germSumCone_left (D none).compact boundaryUnion.apex.compact,
      ← germSumCone_right (D none).compact boundaryUnion.apex.compact,boundaryUnion.past] at hu
    refine hu.trans ⟨?_,?_⟩
    · rintro ⟨h,k⟩ (_|i)
      · exact h
      · change OmitsSide ((boundaryUnion.leg i ≫ p.rightMap) ≫ f) _
        erw [Category.assoc]
        exact k i
    · intro h
      refine ⟨h none,fun i => ?_⟩
      erw [← Category.assoc]
      exact h (some i)

end BoundaryUnion

theorem nonempty_family (D : ι → CoorientedGermRep sources) [Finite ι] : Nonempty (BoundaryUnion D) := by
  refine Finite.induction_empty_option (P := fun α => ∀ f : α → CoorientedGermRep sources,
    Nonempty (BoundaryUnion f)) ?_ ?_ ?_ ι D
  · intro α β e h f
    exact ⟨BoundaryUnion.reindex f e (h _).some⟩
  · exact fun f => ⟨BoundaryUnion.ofEmpty f⟩
  · intro α _ h f
    exact ⟨BoundaryUnion.ofOption f (h _).some⟩

def family (D : ι → CoorientedGermRep sources) [Finite ι] : BoundaryUnion D := (nonempty_family D).some

end Wormholes.Source.SmoothStack.GermRep
