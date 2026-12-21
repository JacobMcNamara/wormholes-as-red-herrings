module

public import Wormholes.BUEndBlocks
public import Wormholes.BURepresentation

/-!
# Sector operators on the original double-commutant morphisms

The fully faithful one-term embedding transfers the sector decomposition
to the actual boundary hom spaces. Their original uniform operator norm
is the supremum of the norms of the sector operators. Identities,
composition and adjoints are computed coordinatewise.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBUvN bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

-- Make the existing submodule norm available under categorical notation here.
local instance boundaryHomGroup (X Y : CBUvN bordisms partitionFunction traceFolds) : NormedAddCommGroup (X ⟶
    Y) :=
  vNNormedAddCommGroup partitionFunction traceFolds X.obj Y.obj

local instance boundaryHomSpace (X Y : CBUvN bordisms partitionFunction traceFolds) : NormedSpace ℂ (X ⟶ Y) :=
  vNNormedSpace partitionFunction traceFolds X.obj Y.obj

/-- Full faithfulness of the single-boundary embedding as a linear isometry. -/
def boundaryHomEquiv (X Y : CBUvN bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] (embedding.{w}.obj X ⟶ embedding.{w}.obj Y) where
  toFun := embedding.{w}.map
  invFun := embedding.{w}.preimage
  left_inv := Functor.preimage_map
  right_inv := embedding.{w}.map_preimage
  map_add' f g := by
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl
  map_smul' c f := by
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl
  norm_map' := embedding_norm

@[simp] theorem boundaryHomEquiv_apply (f : X ⟶ Y) :
    boundaryHomEquiv.{w} X Y f = embedding.{w}.map f := rfl

/-- The multiplicity of a sector on a boundary, viewed as a one-term sum. -/
abbrev manifoldSectorHilbert (i : sectors.Index) (X : CBUvN bordisms partitionFunction traceFolds) :=
  sectorHilbert sectors cylinders i (embedding.{w}.obj X)

/-- Every uniformly bounded family of sector operators comes from a unique
boundary arrow, with equality of uniform norms. -/
def boundaryBlockEquiv (X Y : CBUvN bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] lp (fun i => manifoldSectorHilbert.{w} sectors cylinders i X →L[ℂ]
      manifoldSectorHilbert.{w} sectors cylinders i Y) ∞ :=
  (boundaryHomEquiv.{w} X Y).trans
    (blockEquiv sectors cylinders (embedding.{w}.obj X) (embedding.{w}.obj Y))

@[simp] theorem boundaryBlockEquiv_apply (f : X ⟶ Y) (i : sectors.Index) :
    boundaryBlockEquiv.{w} sectors cylinders X Y f i = sectorMap sectors cylinders i (embedding.{w}.map f) := rfl

@[simp] theorem boundaryBlockEquiv_symm_apply
    (T : lp (fun i => manifoldSectorHilbert.{w} sectors cylinders i X →L[ℂ]
      manifoldSectorHilbert.{w} sectors cylinders i Y) ∞) (i : sectors.Index) :
    sectorMap sectors cylinders i (embedding.{w}.map ((boundaryBlockEquiv.{w} sectors cylinders X Y).symm T)) =
      T i := by
  rw [← boundaryBlockEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

theorem boundaryBlockEquiv_norm (f : X ⟶ Y) :
    ‖boundaryBlockEquiv.{w} sectors cylinders X Y f‖ = ‖BUSum.original f‖ :=
  (boundaryBlockEquiv.{w} sectors cylinders X Y).norm_map f

theorem boundaryBlockEquiv_id (X : CBUvN bordisms partitionFunction traceFolds) (i : sectors.Index) :
    boundaryBlockEquiv.{w} sectors cylinders X X (𝟙 X) i =
      ContinuousLinearMap.id ℂ (manifoldSectorHilbert.{w} sectors cylinders i X) := by
  rw [boundaryBlockEquiv_apply, embedding.{w}.map_id X, sectorMap_id]

theorem boundaryBlockEquiv_comp (f : X ⟶ Y) (g : Y ⟶ V) (i : sectors.Index) :
    boundaryBlockEquiv.{w} sectors cylinders X V (f ≫ g) i =
      (boundaryBlockEquiv.{w} sectors cylinders Y V g i).comp (boundaryBlockEquiv.{w} sectors cylinders X Y
        f i) := by
  rw [boundaryBlockEquiv_apply, boundaryBlockEquiv_apply, boundaryBlockEquiv_apply,
    Functor.map_comp, sectorMap_comp]

theorem boundaryBlockEquiv_dagger (f : X ⟶ Y) (i : sectors.Index) :
    boundaryBlockEquiv.{w} sectors cylinders Y X (vNDagger partitionFunction traceFolds f) i =
      (boundaryBlockEquiv.{w} sectors cylinders X Y f i).adjoint := by
  rw [boundaryBlockEquiv_apply, boundaryBlockEquiv_apply, embedding_dagger, sectorMap_dagger]

end Wormholes.TracePairingData.CBU
