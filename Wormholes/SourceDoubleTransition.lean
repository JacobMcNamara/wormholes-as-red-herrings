module

public import Wormholes.SourceSite

/-!
# Transition diffeomorphism between open images

Two injective local diffeomorphisms on the same manifold identify their
open images. On each inverse branch the transition is a composite of
smooth maps, and the same argument applies to its inverse.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Filter Topology
open scoped Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {S X Y : Spacetime.{u} smoothModel}

theorem transition_smooth (p : S ⟶ X) (q : S ⟶ Y) {g : X.space → Y.space}
    (hg : ∀ z, g (p z) = q z) : ContMDiffOn smoothModel smoothModel ∞ g (Set.range p.toFun) := by
  rintro _ ⟨z,rfl⟩
  let a := p.etale z
  have h := (q.etale.contMDiff _).comp (p z) a.contMDiffAt_localInverse
  refine ContMDiffAt.contMDiffWithinAt (h.congr_of_eventuallyEq ?_)
  filter_upwards [a.localInverse_eventuallyEq_right] with x hx
  exact (congrArg g hx.symm).trans (hg (a.localInverse x))

theorem transition_exists (p : S ⟶ X) (q : S ⟶ Y)
    (hp : Function.Injective p.toFun) (hq : Function.Injective q.toFun)
    (hne : Nonempty S.space) :
    ∃ e : OpenPartialHomeomorph X.space Y.space,
      e.source = Set.range p.toFun ∧ e.target = Set.range q.toFun ∧
      (∀ z, e (p z) = q z) ∧ ContMDiffOn smoothModel smoothModel ∞ e e.source ∧
      ContMDiffOn smoothModel smoothModel ∞ e.symm e.target := by
  have u : IsOpenEmbedding p.toFun :=
    .of_continuous_injective_isOpenMap p.continuous hp p.etale.isOpenMap
  have v : IsOpenEmbedding q.toFun :=
    .of_continuous_injective_isOpenMap q.continuous hq q.etale.isOpenMap
  let e := (u.toOpenPartialHomeomorph p.toFun).symm.trans (v.toOpenPartialHomeomorph q.toFun)
  have hs : e.source = Set.range p.toFun := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Set.preimage_univ, Set.inter_univ]
  have ht : e.target = Set.range q.toFun := by
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Set.preimage_univ, Set.inter_univ]
  have he (z : S.space) : e (p z) = q z :=
    congrArg q.toFun (u.toOpenPartialHomeomorph_left_inv p.toFun (x := z))
  refine ⟨e,hs,ht,he,hs.symm ▸ transition_smooth p q he,?_⟩
  rw [ht]
  apply transition_smooth q p
  intro z
  rw [← he]
  exact e.left_inv (hs.symm ▸ Set.mem_range_self z)

end Wormholes.Spatial.Germ.Spacetime
