module

public import Wormholes.GermRuleSmooth
public import Wormholes.GermRegionInverse

/-!
# Smooth changes of compact regions

An open partial homeomorphism smooth in both directions near the
distinguished sets induces an isomorphism of regions. When the
source is nonempty, every isomorphism has such a representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter CategoryTheory
open scoped Topology Manifold ContDiff

universe v u

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {X : D → Type u}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)] {A B : Region (Rule.smooth smoothModel X)}

def ofSmooth (p : Map A.carrier B.carrier) (hp : Map.Smooth smoothModel smoothModel p) : A ≅ B where
  hom := mk (Rep.ofMap p.partialHomeomorph p.maps hp.forward)
  inv := mk (Rep.ofMap p.partialHomeomorph.symm p.back hp.inverse)
  hom_inv_id := by
    rw [mk_comp, ← mk_ident A, mk_eq]
    intro x hx
    filter_upwards [p.partialHomeomorph.eventually_left_inverse (p.source hx)] with y hy
    exact congrArg some hy
  inv_hom_id := by
    rw [mk_comp, ← mk_ident B, mk_eq]
    intro x hx
    filter_upwards [p.partialHomeomorph.eventually_right_inverse (p.target hx)] with y hy
    exact congrArg some hy

theorem smooth_present_iso (i : A ≅ B) (h : A.carrier.Nonempty) :
    ∃ p : Map A.carrier B.carrier, ∃ hp : Map.Smooth smoothModel smoothModel p,
      mk (Rep.ofMap _ p.maps hp.forward) = i.hom ∧
        mk (Rep.ofMap _ p.back hp.inverse) = i.inv := by
  obtain ⟨p, hf, hg, ef, eg⟩ := present_iso i h
  exact ⟨p, ⟨hf, hg⟩, ef, eg⟩

end Wormholes.Spatial.Germ.Region
