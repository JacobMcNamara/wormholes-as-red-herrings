module

public import Wormholes.SourceTimeTranslationsComponents

/-!
# Grouping the components of a disjoint union with time translations
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components

open CategoryTheory Set

universe u v h v' u' b w w'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {ι : Type w} {κ : Type w'}
  {translations₁ translations₂ translations₃ : CompactTimeTranslations.{u,v,h,v',u',b} sources}

theorem desc_base {D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources} (q : Components D translations₁)
    {Y : sources.XManifold} (f : ∀ i, (D i).translations.ambient ⟶ Y) (i : ι) (x :
      (D i).translations.ambient.base.space) :
    (q.desc f).base ((q.leg i).app.base x) = (f i).base x :=
  congrArg (fun g : (D i).translations.ambient ⟶ Y => g.base x) (q.leg_desc f i)

section
variable (D : κ → CompactTimeTranslations.{u,v,h,v',u',b} sources) (f : ι → κ) (hf : Function.Injective f)
  (q : Components (fun i => D (f i)) translations₁) (r : Components D translations₃)

def subfamily : translations₁.translations.Inclusion translations₃.translations where
  app := q.desc fun i => (r.leg (f i)).app
  injective := by
    intro x y he
    obtain ⟨i,a,rfl⟩ := q.cover x
    obtain ⟨j,b,rfl⟩ := q.cover y
    rw [q.desc_base,q.desc_base] at he
    have e : i = j := hf (r.separate a b he)
    subst j
    exact congrArg (q.leg i).app.base.toFun ((r.leg (f i)).injective he)
  comm t := by
    apply q.ext
    intro i
    rw [← Category.assoc, ← (q.leg i).comm, Category.assoc, q.leg_desc,
      ← Category.assoc (q.leg i).app, q.leg_desc, (r.leg (f i)).comm]
  time x := by
    obtain ⟨i,a,rfl⟩ := q.cover x
    rw [q.desc_base, (r.leg (f i)).time, (q.leg i).time]

theorem subfamily_base (i : ι) (x : (D (f i)).translations.ambient.base.space) :
    (subfamily D f hf q r).app.base ((q.leg i).app.base x) = (r.leg (f i)).app.base x :=
  q.desc_base (fun i => (r.leg (f i)).app) i x

theorem subfamily_leg (i : ι) :
    (q.leg i).comp (subfamily D f hf q r) = r.leg (f i) :=
  Inclusion.ext (q.leg_desc (fun i => (r.leg (f i)).app) i)

theorem subfamily_zeroSlice (i : ι) :
    (q.leg i).zeroSlice ≫ (subfamily D f hf q r).zeroSlice = (r.leg (f i)).zeroSlice := by
  rw [← Inclusion.comp_zeroSlice, subfamily_leg]

end

variable (H' : ι ⊕ κ → CompactTimeTranslations.{u,v,h,v',u',b} sources)
  (q : Components (fun i => H' (.inl i)) translations₁) (p : Components (fun j => H' (.inr j)) translations₂)
  (r : Components H' translations₃)

def pair : translations₁.translations.Pair translations₂.translations translations₃.translations where
  leftInclusion := subfamily H' Sum.inl Sum.inl_injective q r
  rightInclusion := subfamily H' Sum.inr Sum.inr_injective p r
  disjoint := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    obtain ⟨i,a,rfl⟩ := q.cover x
    obtain ⟨j,b,rfl⟩ := p.cover y
    rw [subfamily_base,subfamily_base] at he
    cases r.separate b a he
  cover := by
    intro x
    obtain ⟨i,a,rfl⟩ := r.cover x
    cases i with
    | inl i =>
      exact Or.inl ⟨(q.leg i).app.base a,subfamily_base H' Sum.inl Sum.inl_injective q r i a⟩
    | inr j =>
      exact Or.inr ⟨(p.leg j).app.base a,subfamily_base H' Sum.inr Sum.inr_injective p r j a⟩

theorem pair_left (i : ι) :
    (q.leg i).zeroSlice ≫ (pair H' q p r).leftInclusion.zeroSlice = (r.leg (.inl i)).zeroSlice :=
  subfamily_zeroSlice H' Sum.inl Sum.inl_injective q r i

theorem pair_right (j : κ) :
    (p.leg j).zeroSlice ≫ (pair H' q p r).rightInclusion.zeroSlice = (r.leg (.inr j)).zeroSlice :=
  subfamily_zeroSlice H' Sum.inr Sum.inr_injective p r j

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.Components
