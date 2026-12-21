module

public import Wormholes.GermSpacetime
public import Wormholes.GermRegionBijective
public import Wormholes.GermRegionInclusion
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Open compact regions as spacetimes

An open compact region inherits the smooth atlas of its ambient
manifold. The inclusion identifies the germ along the whole of this
submanifold with the germ along the given region in the ambient
manifold. This includes the empty region.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff

universe u v h

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

/-- The inclusion of an open submanifold is a local diffeomorphism. -/
theorem etale_subtype_val (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
    {M : Type*} [TopologicalSpace M] [ChartedSpace ModelSpace M] (U : Opens M) (x : U) :
    IsLocalDiffeomorphAt smoothModel smoothModel ∞ (Subtype.val : U → M) x := by
  have _ : Nonempty U := ⟨x⟩
  let e := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M)
  let p : PartialDiffeomorph smoothModel smoothModel U M ∞ := {
    __ := e
    contMDiffOn_toFun := (contMDiff_subtype_val (U := U)).contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
      exact contMDiffWithinAt_id.congr (fun _ hz => e.right_inv hz) (e.right_inv hy) }
  exact p.isLocalDiffeomorphAt smoothModel smoothModel ∞ (show x ∈ univ from mem_univ x)

/-- An open compact region is isomorphic to one whose ambient
manifold is the region itself. -/
theorem clopen_model (A : Region (rule.{u} smoothModel)) (ho : IsOpen A.carrier) :
    ∃ Z : Spacetime.{u} smoothModel, ∃ hz : IsCompact (univ : Set Z.space),
      Nonempty (Region.piece (rule smoothModel) (i := Z) univ hz ≅ A) := by
  let U : Opens A.index.space := ⟨A.carrier, ho⟩
  let Z : Spacetime.{u} smoothModel := { space := U }
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp A.compact
  have hz : IsCompact (univ : Set Z.space) := isCompact_univ (X := U)
  let B := Region.piece (rule smoothModel) (i := Z) univ hz
  let p : Region.Rep B A := Region.Rep.ofMap (Subtype.val : U → A.index.space)
    (fun x _ => x.property) (fun _ _ => Eventually.of_forall (etale_subtype_val smoothModel U))
  have hp (x : B.carrier) : (Region.point (Region.mk p) x).val = (x.val : U).val :=
    Option.some.inj (Region.point_mk p x).symm
  have hb : Function.Bijective (Region.point (Region.mk p)) := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply Subtype.ext
      exact (hp x).symm.trans ((congrArg Subtype.val he).trans (hp y))
    · intro y
      exact ⟨⟨y, mem_univ _⟩, Subtype.ext (hp _)⟩
  have _ := Region.iso_of_bijective (Region.mk p) hb
  exact ⟨Z, hz, ⟨asIso (Region.mk p)⟩⟩

end Wormholes.Spatial.Germ.Spacetime
