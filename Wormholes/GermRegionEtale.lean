module

public import Wormholes.GermRuleEtale
public import Wormholes.GermRegionInverse

/-!
# Isomorphisms of regions under the local diffeomorphism rule

The two maps of a smooth neighborhood germ give inverse region maps.
For a nonempty source, every isomorphism under this rule is represented
by a smooth neighborhood germ, with the same forward and inverse maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter CategoryTheory
open scoped Topology Manifold ContDiff

universe v u

variable {D : Type v} {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {X : D → Type u}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ModelSpace (X i)] {A B : Region (Rule.etale smoothModel X)}

def ofEtale (p : Map A.carrier B.carrier) (hp : Map.Smooth smoothModel smoothModel p) : A ≅ B where
  hom := mk (Rep.ofMap p.partialHomeomorph p.maps hp.etale_forward)
  inv := mk (Rep.ofMap p.partialHomeomorph.symm p.back hp.etale_inverse)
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

theorem etale_present_iso (i : A ≅ B) (h : A.carrier.Nonempty) :
    ∃ p : Map A.carrier B.carrier, ∃ hp : Map.Smooth smoothModel smoothModel p,
      mk (Rep.ofMap _ p.maps hp.etale_forward) = i.hom ∧
        mk (Rep.ofMap _ p.back hp.etale_inverse) = i.inv := by
  obtain ⟨p, hf, hg, ef, eg⟩ := present_iso i h
  refine ⟨p, ⟨?_, ?_⟩, ef, eg⟩
  · exact fun x hx => (hf x hx).mono fun _ hy => IsLocalDiffeomorphAt.contMDiffAt hy
  · exact fun x hx => (hg x hx).mono fun _ hy => IsLocalDiffeomorphAt.contMDiffAt hy

end Wormholes.Spatial.Germ.Region
