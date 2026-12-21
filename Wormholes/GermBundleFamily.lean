module

public import Wormholes.GermBundleSum
public import Wormholes.GermSpacetimeComponent

/-!
# Finite disjoint unions of spacetimes with bundles

The inclusions are universal both for bundle morphisms and for
the underlying germs with 𝓧-structure. In particular descending a family of
bundle maps commutes with forgetting the discrete bundle.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory Set
open Spacetime (spaces rule)

universe u v h w t k
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {ι κ : Type k}

structure FamilySum (D : ι → RegionWithBundle action G) where
  apex : RegionWithBundle action G
  leg : ∀ i, D i ⟶ apex
  cover : ∀ x : apex.support, ∃ i y, Region.point (leg i).down.val y = x
  universal : ∀ {T : RegionWithBundle action G} (f : ∀ i, D i ⟶ T),
    ∃! m : apex ⟶ T, ∀ i, leg i ≫ m = f i
  base_universal : ∀ {T : StructuredRegion action} (f : ∀ i, (D i).base ⟶ T),
    ∃! m : apex.base ⟶ T, ∀ i, (leg i).down ≫ m = f i

namespace FamilySum

variable {D : ι → RegionWithBundle action G} (q : FamilySum D) {U : RegionWithBundle action G}

def base : Spacetime.FamilySum (fun i => (D i).base) where
  apex := q.apex.base
  leg i := (q.leg i).down
  cover := q.cover
  universal := q.base_universal

theorem ext {f g : q.apex ⟶ U} (h : ∀ i, q.leg i ≫ f = q.leg i ≫ g) : f = g :=
  (q.universal (fun i => q.leg i ≫ g)).unique h (fun _ => rfl)

def desc (a : ∀ i, D i ⟶ U) : q.apex ⟶ U := (q.universal a).choose

theorem leg_desc (a : ∀ i, D i ⟶ U) (i : ι) : q.leg i ≫ q.desc a = a i :=
  (q.universal a).choose_spec.1 i

theorem desc_down (a : ∀ i, D i ⟶ U) :
    (q.desc a).down = q.base.desc (fun i => (a i).down) := by
  apply q.base.ext
  intro i
  rw [q.base.leg_desc]
  exact congrArg (fun f : D i ⟶ U => f.down) (q.leg_desc a i)

def ofEmpty (D : ι → RegionWithBundle action G) [IsEmpty ι] : FamilySum D where
  apex := empty action G
  leg i := isEmptyElim i
  cover x := (notMem_empty _ x.property).elim
  universal {T} _ :=
    ⟨fromEmpty T, fun i => isEmptyElim i, fun f _ => empty_ext f _⟩
  base_universal {T} _ :=
    ⟨StructuredRegion.fromEmpty (Spacetime.emptyStructuredRegion action) rfl T, fun i => isEmptyElim i,
      fun _ _ => (StructuredRegion.initial (Spacetime.emptyStructuredRegion action) rfl T).2.elim _ _⟩

def ofOption (D : Option ι → RegionWithBundle action G) (s : FamilySum (fun i => D (some i))) :
    FamilySum D := by
  let b := sum (D none) s.apex
  let l : ∀ i, D i ⟶ b.apex
    | none => b.leftMap
    | some i => s.leg i ≫ b.rightMap
  let t := Spacetime.FamilySum.ofOption (fun i => (D i).base) s.base
  have hd (i : Option ι) : (l i).down = t.leg i := by cases i <;> rfl
  refine ⟨b.apex, l, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, y, hy⟩ := t.cover x
    exact ⟨i, y, by rw [hd]; exact hy⟩
  · intro T f
    obtain ⟨m, hm, _⟩ := s.universal fun i => f (some i)
    obtain ⟨n, ⟨hn, hn'⟩, _⟩ := b.universal (f none) m
    refine ⟨n, ?_, ?_⟩
    · rintro (_ | i)
      · exact hn
      · change (s.leg i ≫ b.rightMap) ≫ n = _
        rw [Category.assoc, hn', hm]
    · intro g hg
      apply b.ext
      · exact (hg none).trans hn.symm
      · apply s.ext
        intro i
        rw [hn', hm, ← Category.assoc]
        exact hg (some i)
  · intro T f
    simp only [hd]
    exact t.universal f

def reindex (D : κ → RegionWithBundle action G) (e : ι ≃ κ) (s : FamilySum (D ∘ e)) : FamilySum D := by
  let l (j : κ) : D j ⟶ s.apex :=
    eqToHom (congrArg D (e.apply_symm_apply j).symm) ≫ s.leg (e.symm j)
  have hl (i : ι) : l (e i) = s.leg i := by
    have h (j : ι) (he : i = j) :
        eqToHom (congrArg (D ∘ e) he) ≫ s.leg j = s.leg i := by
      subst j
      rw [eqToHom_refl, Category.id_comp]
    exact h _ (e.symm_apply_apply i).symm
  refine ⟨s.apex, l, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, y, hy⟩ := s.cover x
    exact ⟨e i, y, by rw [hl]; exact hy⟩
  · intro T f
    obtain ⟨m, hm, hu⟩ := s.universal fun i => f (e i)
    refine ⟨m, ?_, fun g hg => hu g (fun i => ?_)⟩
    · intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hl]
      exact hm i
    · rw [← hl]
      exact hg (e i)
  · intro T f
    obtain ⟨m, hm, hu⟩ := s.base_universal fun i => f (e i)
    refine ⟨m, ?_, fun g hg => hu g (fun i => ?_)⟩
    · intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hl]
      exact hm i
    · rw [← hl]
      exact hg (e i)

end FamilySum

theorem nonempty_familySum (D : ι → RegionWithBundle action G) [Finite ι] : Nonempty (FamilySum D) := by
  refine Finite.induction_empty_option (P := fun α => ∀ f : α → RegionWithBundle action G,
    Nonempty (FamilySum f)) ?_ ?_ ?_ ι D
  · intro α β e h f
    exact ⟨FamilySum.reindex f e (h _).some⟩
  · exact fun f => ⟨FamilySum.ofEmpty f⟩
  · intro α _ h f
    exact ⟨FamilySum.ofOption f (h _).some⟩

def familySum (D : ι → RegionWithBundle action G) [Finite ι] : FamilySum D :=
  (nonempty_familySum D).some

end Wormholes.Spatial.Germ.RegionWithBundle
