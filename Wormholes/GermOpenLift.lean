module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Lifting an open embedding into an open subset

Compose the embedding with the partial inverse of the open inclusion.
This retains exactly the points whose images belong to the selected set.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Topology

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  {f : X → Z} {U : Set Z} [Nonempty X] [Nonempty U]
  (hf : IsOpenEmbedding f) (hU : IsOpen U)

def openLift : OpenPartialHomeomorph X U :=
  (hf.toOpenPartialHomeomorph f).trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → Z)).symm

theorem openLift_source : (openLift hf hU).source = f ⁻¹' U := by
  simp only [openLift, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, Subtype.range_coe, Set.univ_inter]

theorem openLift_apply {x : X} (hx : f x ∈ U) : ((openLift hf hU) x : Z) = f x :=
  hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv _ ⟨⟨f x,hx⟩,rfl⟩

theorem openLift_target {z : U} : z ∈ (openLift hf hU).target ↔ z.val ∈ Set.range f := by
  simp only [openLift, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Set.univ_inter, Set.mem_preimage]

theorem openLift_symm {z : U} (hz : z ∈ (openLift hf hU).target) :
    f ((openLift hf hU).symm z) = z.val :=
  hf.toOpenPartialHomeomorph_right_inv f ((openLift_target hf hU).mp hz)

end Wormholes.Spatial.Germ
