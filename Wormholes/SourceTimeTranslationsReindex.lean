module

public import Wormholes.SourceTimeTranslationsComponents
public import Wormholes.SourceTimeTranslationsEmpty

/-!
# Reindexing a finite disjoint union with time translations

An equivalence of index sets reindexes the inclusions of the components.
The ambient 𝓧-manifold and its translations stay fixed. For the empty
family use the empty 𝓧-manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

open CategoryTheory

universe u v h v' u' b w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {ι κ : Type w}

def reindex (D : κ → CompactTimeTranslations.{u,v,h,v',u',b} sources) (e : ι ≃ κ)
    {compactTranslations : CompactTimeTranslations.{u,v,h,v',u',b} sources} (q : Components (D ∘ e) compactTranslations) :
      Components D compactTranslations := by
  let l := Equiv.piCongrLeft (fun j => (D j).translations.Inclusion compactTranslations.translations) e q.leg
  have hl (i : ι) : l (e i) = q.leg i :=
    Equiv.piCongrLeft_apply_apply (fun j => (D j).translations.Inclusion compactTranslations.translations) e q.leg i
  refine ⟨l,?_,?_,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨i,x,hx⟩ := q.cover z
    exact ⟨e i,x,by rw [hl]; exact hx⟩
  · intro i j x y h
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    rw [hl,hl] at h
    exact congrArg e (q.separate x y h)
  · intro Y f
    refine (existsUnique_congr ?_).mp (q.universal fun i => f (e i))
    exact fun _ => e.forall_congr fun i => by rw [hl]
  · intro Y f
    refine (existsUnique_congr ?_).mp (q.zeroSlice_universal fun i => f (e i))
    exact fun _ => e.forall_congr fun i => by rw [hl]
  · intro Y f
    exact (q.future f).trans (e.forall_congr fun i => by rw [hl]; exact Iff.rfl)
  · intro Y f
    exact (q.past f).trans (e.forall_congr fun i => by rw [hl]; exact Iff.rfl)

def empty (sources : SmoothStack.{u,v,h,v',u'} smoothModel) : CompactTimeTranslations.{u,v,h,v',u',b}
    sources where
  SpatialFactor := PEmpty.{b+1}
  translations := emptyTranslations sources

def ofEmpty (D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources) [IsEmpty ι] :
    Components D (empty sources) where
  leg i := isEmptyElim i
  cover z := by
    let _ : IsEmpty (empty.{u,v,h,v',u',b} sources).translations.ambient.base.space :=
      emptyTranslations_isEmpty.{u,v,h,v',u',b} sources
    exact isEmptyElim z
  separate {i} := isEmptyElim i
  universal {Y} _ :=
    ⟨(emptyTranslations_initial sources).to Y,fun i => isEmptyElim i,
      fun _ _ => (emptyTranslations_initial sources).hom_ext _ _⟩
  zeroSlice_universal {Y} _ :=
    ⟨(emptySlice_initial sources).to Y,fun i => isEmptyElim i,
      fun _ _ => (emptySlice_initial sources).hom_ext _ _⟩
  future f := ⟨fun _ i => isEmptyElim i,fun _ => emptySlice_omits sources f _⟩
  past f := ⟨fun _ i => isEmptyElim i,fun _ => emptySlice_omits sources f _⟩

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components
