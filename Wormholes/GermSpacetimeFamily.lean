module

public import Wormholes.GermSpacetimeSum
public import Mathlib.Data.Fintype.Option

/-!
# Finite disjoint unions of regions with 𝓧-structure

The empty manifold with its unique germ of 𝓧-structure gives the
empty union. Binary disjoint union of the ambient manifolds gives
the induction step. Each point of the resulting region comes from
a summand.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory
open scoped Manifold ContDiff

universe u v h w k
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {ι κ : Type k}

def empty (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : Spacetime.{u} smoothModel := by
  letI := ChartedSpace.empty ModelSpace (ULift.{u} Empty)
  exact { space := ULift.{u} Empty }

def emptyStructuredRegion (action : Action (rule smoothModel) sheaves) : StructuredRegion action :=
  StructuredRegion.piece action (i := empty smoothModel) isCompact_empty (SectionGerm.emptyUnique (sheaves
    (empty smoothModel))).default

theorem sumCone_cover (A B : StructuredRegion action) (x : (sumCone A B).apex.region.carrier) :
    (∃ y, Region.point (sumCone A B).leftMap.val y = x) ∨
      (∃ y, Region.point (sumCone A B).rightMap.val y = x) := by
  rcases x.property with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
  · exact Or.inl ⟨⟨y,hy⟩, Subtype.ext ((sumCone_left A B ⟨y,hy⟩).trans ey)⟩
  · exact Or.inr ⟨⟨y,hy⟩, Subtype.ext ((sumCone_right A B ⟨y,hy⟩).trans ey)⟩

structure FamilySum (D : ι → StructuredRegion action) where
  apex : StructuredRegion action
  leg : ∀ i, D i ⟶ apex
  cover : ∀ x : apex.region.carrier, ∃ i y, Region.point (leg i).val y = x
  universal : ∀ {T : StructuredRegion action} (f : ∀ i, D i ⟶ T),
    ∃! m : apex ⟶ T, ∀ i, leg i ≫ m = f i

namespace FamilySum

theorem ext {D : ι → StructuredRegion action} (s : FamilySum D) {T : StructuredRegion action} {f g : s.apex ⟶ T}
    (h : ∀ i, s.leg i ≫ f = s.leg i ≫ g) : f = g :=
  (s.universal (fun i => s.leg i ≫ g)).unique h (fun _ => rfl)

def ofEmpty (D : ι → StructuredRegion action) [IsEmpty ι] : FamilySum D where
  apex := emptyStructuredRegion action
  leg i := isEmptyElim i
  cover x := (notMem_empty _ x.property).elim
  universal {T} _ :=
    ⟨StructuredRegion.fromEmpty (emptyStructuredRegion action) rfl T, fun i => isEmptyElim i,
      fun _ _ => (StructuredRegion.initial (emptyStructuredRegion action) rfl T).2.elim _ _⟩

def ofOption (D : Option ι → StructuredRegion action) (s : FamilySum (fun i => D (some i))) :
    FamilySum D where
  apex := (sumCone (D none) s.apex).apex
  leg
    | none => (sumCone (D none) s.apex).leftMap
    | some i => s.leg i ≫ (sumCone (D none) s.apex).rightMap
  cover x := by
    rcases sumCone_cover (D none) s.apex x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨none, y, hy⟩
    obtain ⟨i, z, hz⟩ := s.cover y
    refine ⟨some i, z, ?_⟩
    change Region.point ((s.leg i).val ≫ (sumCone (D none) s.apex).rightMap.val) z = x
    rw [Region.point_comp, hz, hy]
  universal := by
    intro T f
    let q := sumCone (D none) s.apex
    obtain ⟨m, hm, _⟩ := s.universal fun i => f (some i)
    obtain ⟨n, ⟨hn, hn'⟩, _⟩ := q.universal (f none) m
    refine ⟨n, ?_, ?_⟩
    · rintro (_ | i)
      · exact hn
      · change (s.leg i ≫ q.rightMap) ≫ n = _
        rw [Category.assoc, hn', hm]
    · intro g hg
      apply q.ext
      · exact (hg none).trans hn.symm
      · apply s.ext
        intro i
        rw [hn', hm, ← Category.assoc]
        exact hg (some i)

def reindex (D : κ → StructuredRegion action) (e : ι ≃ κ) (s : FamilySum (D ∘ e)) : FamilySum D := by
  let l (j : κ) : D j ⟶ s.apex :=
    eqToHom (congrArg D (e.apply_symm_apply j).symm) ≫ s.leg (e.symm j)
  have hl (i : ι) : l (e i) = s.leg i := by
    have h (j : ι) (he : i = j) :
        eqToHom (congrArg (D ∘ e) he) ≫ s.leg j = s.leg i := by
      subst j
      rw [eqToHom_refl, Category.id_comp]
    exact h _ (e.symm_apply_apply i).symm
  refine ⟨s.apex, l, ?_, ?_⟩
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

end FamilySum

theorem nonempty_familySum (D : ι → StructuredRegion action) [Finite ι] : Nonempty (FamilySum D) := by
  refine Finite.induction_empty_option (P := fun α => ∀ f : α → StructuredRegion action,
    Nonempty (FamilySum f)) ?_ ?_ ?_ ι D
  · intro α β e h f
    exact ⟨FamilySum.reindex f e (h _).some⟩
  · exact fun f => ⟨FamilySum.ofEmpty f⟩
  · intro α _ h f
    exact ⟨FamilySum.ofOption f (h _).some⟩

def familySum (D : ι → StructuredRegion action) [Finite ι] : FamilySum D :=
  (nonempty_familySum D).some

end Wormholes.Spatial.Germ.Spacetime
