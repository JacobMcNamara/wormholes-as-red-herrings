module

public import Wormholes.SpatialBoundaryCoequalizer

/-!
# Composition followed by the super-trace

After gluing two regions along one common boundary, identify the
two remaining families of components. The resulting maps are
characterized by the two sets of compatibility equations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryPushout

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {A B X : Boundary.{w} Component} {M N : E}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
    {c : ComponentMaps componentFunctor B N} {d : ComponentMaps componentFunctor A N}

def close (p : BoundaryPushout b c) (q : BoundaryCoequalizer (post componentFunctor a p.leftMap)
    (post componentFunctor d p.rightMap)) :
    BoundaryPushout (join componentFunctor b a) (join componentFunctor c d) where
  apex := q.apex
  leftMap := p.leftMap ≫ q.map
  rightMap := p.rightMap ≫ q.map
  match_ends := by
    rw [post_join, post_join, join_eq]
    refine ⟨p.comm q.map, ?_⟩
    rw [post_comp, post_comp, q.match_ends]
  universal := by
    intro T u v huv
    rw [post_join, post_join, join_eq] at huv
    obtain ⟨f, ⟨fl, fr⟩, _⟩ := p.universal u v huv.1
    obtain ⟨g, hg, _⟩ := q.universal f (by
      rw [← post_comp, ← post_comp, fl, fr]
      exact huv.2)
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · rw [Category.assoc, hg, fl]
    · rw [Category.assoc, hg, fr]
    · rintro k ⟨kl, kr⟩
      apply q.ext
      rw [hg]
      apply p.ext
      · rw [← Category.assoc, kl, fl]
      · rw [← Category.assoc, kr, fr]

/-- Changing the common boundary preserves the pushout if it gives
the same compatibility condition for every pair of maps out of the regions. -/
def replace (p : BoundaryPushout b c) {x : ComponentMaps componentFunctor X M}
    {y : ComponentMaps componentFunctor X N}
    (h : ∀ {T : E} (u : M ⟶ T) (v : N ⟶ T),
      post componentFunctor x u = post componentFunctor y v ↔ post componentFunctor b u =
        post componentFunctor c v) : BoundaryPushout x y where
  apex := p.apex
  leftMap := p.leftMap
  rightMap := p.rightMap
  match_ends := (h p.leftMap p.rightMap).mpr p.match_ends
  universal u v huv := p.universal u v ((h u v).mp huv)

def flip (p : BoundaryPushout b c) : BoundaryPushout c b where
  apex := p.apex
  leftMap := p.rightMap
  rightMap := p.leftMap
  match_ends := p.match_ends.symm
  universal := by
    intro T u v huv
    obtain ⟨k, ⟨kl, kr⟩, hk⟩ := p.universal v u huv.symm
    exact ⟨k, ⟨kr, kl⟩, fun z hz => hk z ⟨hz.2, hz.1⟩⟩

theorem comparison (p q : BoundaryPushout b c) :
    ∃ i : p.apex ≅ q.apex, p.leftMap ≫ i.hom = q.leftMap ∧ p.rightMap ≫ i.hom = q.rightMap := by
  obtain ⟨f, ⟨fl, fr⟩, _⟩ := p.universal q.leftMap q.rightMap q.match_ends
  obtain ⟨g, ⟨gl, gr⟩, _⟩ := q.universal p.leftMap p.rightMap p.match_ends
  refine ⟨⟨f, g, ?_, ?_⟩, fl, fr⟩
  · apply p.ext <;> simp only [← Category.assoc, fl, fr, gl, gr, Category.comp_id]
  · apply q.ext <;> simp only [← Category.assoc, gl, gr, fl, fr, Category.comp_id]

end Wormholes.Spatial.Germ.Outward.BoundaryPushout
