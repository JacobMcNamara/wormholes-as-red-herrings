module

public import Wormholes.UnitaryIntertwiners
public import Wormholes.SectorInnerProduct
public import Wormholes.MultiplierNaturality

/-!
# Comparison unitaries on projection ranges

Naturality for bordisms extends to the double commutant. In particular,
each comparison intertwines the projections in the two realizations, so it
restricts to a unitary between the two closed ranges. These restricted maps
transport the labels of all simple object vectors, even before imposing any conditions
on the chosen family of projection objects.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.EuclideanEvolution.UnitaryIntertwiner

universe h h' b b' e e'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders} {evolution₂ :
    EuclideanEvolution.{h'} spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
  (u : evolution₁.UnitaryIntertwiner evolution₂)
  (K : ∀ A B, HomKetData.{h,b,e} evolution₁ A B)
  (J : ∀ A B, HomKetData.{h',b',e'} evolution₂ A B)

theorem lift_natural {A B : Obj} {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (x : evolution₁.stateSpace A) :
    u.app B (lift K hT x) = lift J hT (u.app A x) :=
  DFunLike.congr_fun ((op_natural_iff_lift_natural K J
    (fun A => (u.app A).toContinuousLinearEquiv.toContinuousLinearMap) traceFolds).mp
      (fun A B f => ContinuousLinearMap.ext (u.natural A B f)) A B leftFamily hT) x

theorem liftProjector_natural (X : ProjectorImage bordisms partitionFunction traceFolds)
    (x : evolution₁.stateSpace X.obj) :
    u.app X.obj (liftProjector K X x) = liftProjector J X (u.app X.obj x) :=
  u.lift_natural K J X.isProjector.mem x

theorem supportedLift_natural {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y)
    (x : evolution₁.stateSpace X.obj) :
    u.app Y.obj (supportedLift K f x) = supportedLift J f (u.app X.obj x) :=
  u.lift_natural K J (show InBicommutant partitionFunction traceFolds f.val from f.property.1) x

/-- Restrict the comparison and its inverse to the two projection ranges. -/
def block (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageHilbert K X ≃ₗᵢ[ℂ] imageHilbert J X where
  toFun x := ⟨u.app X.obj x, by
    apply (mem_projSpace _ _).mpr
    rw [← u.liftProjector_natural K J, projSpace_fixed]⟩
  invFun y := ⟨(u.app X.obj).symm y, by
    apply (mem_projSpace _ _).mpr
    apply (u.app X.obj).injective
    rw [u.liftProjector_natural K J, LinearIsometryEquiv.apply_symm_apply, projSpace_fixed]⟩
  left_inv x := Subtype.ext ((u.app X.obj).symm_apply_apply x)
  right_inv y := Subtype.ext ((u.app X.obj).apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add (u.app X.obj) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (u.app X.obj) c x.val)
  norm_map' x := (u.app X.obj).norm_map x.val

@[simp]
theorem block_apply (X : ProjectorImage bordisms partitionFunction traceFolds) (x : imageHilbert K X) :
    (u.block K J X x : evolution₂.stateSpace X.obj) = u.app X.obj x := rfl

@[simp]
theorem block_symm_apply (X : ProjectorImage bordisms partitionFunction traceFolds) (y : imageHilbert J X) :
    ((u.block K J X).symm y : evolution₁.stateSpace X.obj) = (u.app X.obj).symm y := rfl

/-- The block unitaries intertwine all projected arrows. -/
theorem block_natural {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y)
    (x : imageHilbert K X) :
    u.block K J Y (imageAction K f x) = imageAction J f (u.block K J X x) := by
  apply Subtype.ext
  rw [u.block_apply, imageAction_apply, imageAction_apply,
    u.block_apply, u.supportedLift_natural K J]

/-- The comparison transports simple object vectors by its blocks on their sources. -/
theorem imageVector_eq {I : Type*} (W : I → ProjectorImage bordisms partitionFunction traceFolds) (A : Obj)
    (v : ImageVectorData K W A) :
    u.app A (imageVector K W A v) =
      imageVector J W A (mapImageVectorData K J W (fun i => u.block K J (W i)) A v) :=
  congrArg Subtype.val (u.block_natural K J v.2.1 v.2.2)

end Wormholes.TracePairingData.EuclideanEvolution.UnitaryIntertwiner
