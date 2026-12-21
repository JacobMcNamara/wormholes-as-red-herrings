module

public import Wormholes.BURegularEmbedding
public import Wormholes.BUHilbertSchmidt
public import Wormholes.BUHSProjectorCriterion

/-!
# Kets for projections onto simple summands

In an orthogonal decomposition of a spatial manifold into simple
objects, the projection onto each copy of μ is Hilbert–Schmidt.
Its squared Hilbert–Schmidt norm is d_μ.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

attribute [local irreducible] regularMap
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000

include cylinders

/-- A partial isometry identity measured in the Hilbert norm. -/
theorem norm_sq_of_regular_square (p : bordisms.HSHom partitionFunction B B)
    (x : bordisms.HSHom partitionFunction A B)
    (c : ℝ) (h : regularMap.{w} partitionFunction traceFolds A B x ≫ regularMap partitionFunction traceFolds
      B B p = regularMap partitionFunction traceFolds A B x)
    (he : dagger (regularMap.{w} partitionFunction traceFolds A B x) ≫ regularMap partitionFunction traceFolds
      A B x =
      (c : ℂ) • regularMap partitionFunction traceFolds B B p) :
    ‖x‖ ^ 2 = c * ‖p‖ ^ 2 := by
  have hx : (compose partitionFunction traceFolds A B B).flip x p = x := by
    apply regularMap_injective.{w} cylinders partitionFunction traceFolds A B
    rw [ContinuousLinearMap.flip_apply, regularMap_comp, h]
  have hy : (compose partitionFunction traceFolds B A B).flip (bordisms.dagger partitionFunction x) x =
    (c : ℂ) • p := by
    apply regularMap_injective.{w} cylinders partitionFunction traceFolds B B
    rw [ContinuousLinearMap.flip_apply, regularMap_comp, regularMap_dagger, he, map_smul]
  have hh := ((compose partitionFunction traceFolds A B B).flip x).adjoint_inner_right p x
  rw [flip_compose_adjoint, hx, hy, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  exact hh.symm

private theorem identity_image (X : ProjectorImage bordisms partitionFunction traceFolds) (hX : X.IsMinimal)
    (j : X ⟶ I[B]) (hj : j ≫ imageDagger partitionFunction traceFolds j = 𝟙 X) :
    ∃ p : bordisms.HSHom partitionFunction B B, regularArrow partitionFunction traceFolds p =
      imageDagger partitionFunction traceFolds j ≫ j ∧
      ‖p‖ ^ 2 = X.dimension cylinders hX := by
  let a := X.hsProjector cylinders hX
  let x : bordisms.HSHom partitionFunction X.obj B := a.outKet j
  have hx : regularL partitionFunction traceFolds x = j.val := a.outKet_regular j
  have hd : regularL partitionFunction traceFolds (bordisms.dagger partitionFunction x) =
    (imageDagger partitionFunction traceFolds j).val := by
    have hu := a.inKet_regular (imageDagger partitionFunction traceFolds j)
    rw [ProjectorImage.HSProjector.inKet, imageDagger_invol] at hu
    exact hu
  let p := compose partitionFunction traceFolds B X.obj B x (bordisms.dagger partitionFunction x)
  have hp : regularL partitionFunction traceFolds p = (imageDagger partitionFunction traceFolds j ≫ j).val := by
    unfold p
    rw [regularL_compose, hx, hd]
    rfl
  refine ⟨p, Subtype.ext hp, ?_⟩
  have hfix : compose partitionFunction traceFolds X.obj B B p x = x := by
    apply regularL_injective partitionFunction traceFolds cylinders
    rw [regularL_compose, hx, hp]
    exact congrArg (fun f : X ⟶ I[B] => f.val)
      (show j ≫ imageDagger partitionFunction traceFolds j ≫ j = j by rw [← Category.assoc, hj, Category.id_comp])
  have hh := ((compose partitionFunction traceFolds B X.obj B).flip (bordisms.dagger partitionFunction
    x)).adjoint_inner_right x p
  rw [flip_compose_adjoint, bordisms.dagger_invol, ContinuousLinearMap.flip_apply, hfix] at hh
  change inner ℂ x x = inner ℂ p p at hh
  rw [ProjectorImage.dimension_eq_of_isometry cylinders hX j hj x hx,
    norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg RCLike.re hh.symm

namespace SectorIn

variable (i : SectorIn (ofProjector.{w} (identityProjector partitionFunction traceFolds B)))

theorem exists_range_ket :
    ∃ p : bordisms.HSHom partitionFunction B B, i.range = regularMap.{w} partitionFunction traceFolds B B p ∧
      ‖p‖ ^ 2 = i.obj.dimension cylinders i.minimal := by
  let j : i.obj ⟶ I[B] := imageCompress (X := i.obj) (Y := I[B]) i.inclusion
  have hj : j ≫ imageDagger partitionFunction traceFolds j = 𝟙 i.obj := by
    apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, imageEmbedding_dagger,
      show imageEmbedding.{w}.map j = i.inclusion from imageMap_compress i.inclusion]
    exact i.isometry
  obtain ⟨p,hp,hn⟩ := identity_image (B := B) cylinders i.obj i.minimal j hj
  refine ⟨p,?_,hn⟩
  rw [regularMap_apply, hp, imageMap_comp, imageMap_dagger]
  unfold j
  rw [imageMap_compress]
  rfl

end SectorIn

end Wormholes.TracePairingData.CBU
