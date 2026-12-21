module

public import Wormholes.BUFiniteTwist
public import Wormholes.BUFiniteImageTest
public import Wormholes.BUFiniteTensorTest
public import Wormholes.BUImageTwistTensor

/-!
# The pivotal ratio is the geometric twist on finite objects

Naturality and the action on minimal projections determine the ratio on
all represented images. The twist on disjoint unions then determines its
action on tensor products of arbitrary finite objects.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 28000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


attribute [local irreducible] finiteTwist

theorem finiteTwist_image (a : A.HSProjector)
    (ha : IsFiniteDimensional cylinders (ofProjector.{w} A)) :
    finiteTwist symmetricLaws boundaryGeometry ha = imageMap (symmetricLaws.twistIso a
      boundaryGeometry.twistLaws).hom :=
  finite_end_projection symmetricLaws boundaryGeometry.twistLaws (fun h =>
    finiteTwist symmetricLaws boundaryGeometry h)
    (fun hx hy f => finiteTwist_natural symmetricLaws boundaryGeometry hx hy f)
      (finiteTwist_sector symmetricLaws boundaryGeometry) a ha

theorem finiteTwist_image_tensor (a : A.HSProjector) (b : B.HSProjector)
    (ha : IsFiniteDimensional cylinders (ofProjector.{w} A))
    (hb : IsFiniteDimensional cylinders (ofProjector.{w} B)) :
    finiteTwist symmetricLaws boundaryGeometry (ha.tensor symmetricLaws boundaryGeometry hb) =
      (finiteTwist symmetricLaws boundaryGeometry ha ⊠ₘ finiteTwist symmetricLaws boundaryGeometry hb) := by
  have hp : IsFiniteDimensional cylinders (ofProjector.{w} (symmetricLaws.prod A B)) := by
    rw [IsFiniteDimensional, dimension_of_hsProjector cylinders (symmetricLaws.prodHSProjector a b)]
    exact ENNReal.ofReal_ne_top
  apply (cancel_mono (imageTensor symmetricLaws A B).hom).mp
  rw [← finiteTwist_natural symmetricLaws boundaryGeometry (ha.tensor symmetricLaws boundaryGeometry hb) hp,
    finiteTwist_image symmetricLaws boundaryGeometry (symmetricLaws.prodHSProjector a b),
      finiteTwist_image symmetricLaws boundaryGeometry a,
    finiteTwist_image symmetricLaws boundaryGeometry b, imageTwist_tensor]

theorem finiteTwist_tensor (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y) :
    finiteTwist symmetricLaws boundaryGeometry (hx.tensor symmetricLaws boundaryGeometry hy) =
      (finiteTwist symmetricLaws boundaryGeometry hx ⊠ₘ finiteTwist symmetricLaws boundaryGeometry hy) :=
  finite_tensor_end_of_sectors symmetricLaws boundaryGeometry (fun h =>
    finiteTwist symmetricLaws boundaryGeometry h)
    (fun a b f => finiteTwist_natural symmetricLaws boundaryGeometry a b f)
    (fun A B ha hb => finiteTwist_image_tensor symmetricLaws boundaryGeometry (A.hsProjector cylinders ha)
      (B.hsProjector cylinders hb)
      ((sector_of_minimal cylinders A ha).finiteDimensional cylinders)
        ((sector_of_minimal cylinders B hb).finiteDimensional cylinders)) hx hy


attribute [local semireducible] CBU.instCategory

private theorem realSign (s : ℂ) (hs : s ^ 2 = 1) : star s = s := by
  rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]

private theorem sign_laws (s : ℂ) (hs : s ^ 2 = 1) :
    (s • 𝟙 Y) ≫ (s • 𝟙 Y) = 𝟙 Y ∧ dagger (s • 𝟙 Y) = s • 𝟙 Y := by
  rw [Linear.smul_comp, Category.id_comp, smul_smul, ← sq, hs, one_smul, dagger_smul, dagger_id,
    realSign s hs]
  exact ⟨rfl, rfl⟩

private theorem lift_one (f : Y ⟶ X) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : f ≫ a = b ≫ f) (k : dagger f ≫ b = a ≫ dagger f)
    (hb : b ≫ b = 𝟙 Y ∧ dagger b = b) :
    f ≫ a ≫ a = f ≫ 𝟙 X ∧ f ≫ dagger a = f ≫ a := by
  constructor
  · rw [← Category.assoc, h, Category.assoc, h, ← Category.assoc, hb.1,
      Category.id_comp, Category.comp_id]
  · have he := congrArg dagger k
    rw [dagger_comp, dagger_comp, dagger_dagger] at he
    rw [← he, h, hb.2]

attribute [local irreducible] CBU.instCategory

private theorem jointEq (cylinders : bordisms.CylinderSemigroup) (f g : X ⟶ X) (h : ∀ A :
    ProjectorImage bordisms partitionFunction traceFolds,
    A.IsMinimal → ∀ v : ofProjector A ⟶ X, v ≫ f = v ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  apply d.hom_ext
  intro i
  have h' := h i.val.obj i.val.minimal
  rw [h']

attribute [local semireducible] CBU.instCategory

private theorem lift_laws
    (m : ∀ {X : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders X → (X ⟶ X))
    (hm : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ Y), f ≫ m hy = m hx ≫ f)
    (h : ∀ (A : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal),
      let a := (sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders
      m a ≫ m a = 𝟙 _ ∧ dagger (m a) = m a)
    (hx : IsFiniteDimensional cylinders X) :
    m hx ≫ m hx = 𝟙 X ∧ dagger (m hx) = m hx := by
  have he (A : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) (f : ofProjector A ⟶ X) :
      f ≫ m hx ≫ m hx = f ≫ 𝟙 X ∧ f ≫ dagger (m hx) = f ≫ m hx :=
    lift_one f (m hx) (m ((sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders))
      (hm _ hx f) (hm hx _ (dagger f)) (h A ha)
  exact ⟨jointEq cylinders _ _ (fun A ha f => (he A ha f).1),
    jointEq cylinders _ _ (fun A ha f => (he A ha f).2)⟩

private theorem finiteTwist_laws (hx : IsFiniteDimensional cylinders X) :
    finiteTwist symmetricLaws boundaryGeometry hx ≫ finiteTwist symmetricLaws boundaryGeometry hx = 𝟙 X ∧
      dagger (finiteTwist symmetricLaws boundaryGeometry hx) = finiteTwist symmetricLaws boundaryGeometry
      hx := by
  refine lift_laws (fun h => finiteTwist symmetricLaws boundaryGeometry h) (fun a b f =>
    finiteTwist_natural symmetricLaws boundaryGeometry a b f) ?_ hx
  intro A ha
  dsimp only
  rw [finiteTwist_sector symmetricLaws boundaryGeometry A ha]
  exact sign_laws _ (symmetricLaws.parityOf_sq boundaryGeometry.twistLaws ha)

theorem finiteTwist_square (hx : IsFiniteDimensional cylinders X) :
    finiteTwist symmetricLaws boundaryGeometry hx ≫ finiteTwist symmetricLaws boundaryGeometry hx = 𝟙 X :=
  (finiteTwist_laws symmetricLaws boundaryGeometry hx).1

theorem finiteTwist_self (hx : IsFiniteDimensional cylinders X) :
    dagger (finiteTwist symmetricLaws boundaryGeometry hx) = finiteTwist symmetricLaws boundaryGeometry hx :=
  (finiteTwist_laws symmetricLaws boundaryGeometry hx).2

private theorem twist_id (a : A.HSProjector) (e : boundaryOps.twist A.obj = boundaryOps.ident A.obj) :
    (symmetricLaws.twistIso a boundaryGeometry.twistLaws).hom = 𝟙 _ := by
  have h := symmetricLaws.realizesPost_ident A
  rw [← e] at h
  unfold BoundaryOps.SymmetricLaws.RealizesPost at h
  exact Subtype.ext h.symm

private theorem unit_of_iso (hx : IsFiniteDimensional cylinders X) (a : A.HSProjector)
    (e : boundaryOps.twist A.obj = boundaryOps.ident A.obj) (i : X ≅ ofProjector A) :
    finiteTwist symmetricLaws boundaryGeometry hx = 𝟙 X := by
  have hp : IsFiniteDimensional cylinders (ofProjector.{w} A) := by
    rw [IsFiniteDimensional, dimension_of_hsProjector cylinders a]
    exact ENNReal.ofReal_ne_top
  apply (cancel_mono i.hom).mp
  rw [← finiteTwist_natural symmetricLaws boundaryGeometry hx hp i.hom, finiteTwist_image symmetricLaws
    boundaryGeometry a, twist_id symmetricLaws boundaryGeometry a e,
    imageMap_id, Category.id_comp, Category.comp_id]

theorem finiteTwist_unit (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :
    finiteTwist.{w} symmetricLaws boundaryGeometry ((tensorUnit_simple cylinders spatial partitionFunction
      traceFolds).finiteDimensional cylinders) =
      𝟙 (tensorUnit.{w} spatial partitionFunction traceFolds) :=
  unit_of_iso symmetricLaws boundaryGeometry _ (ProjectorImage.emptyHSProjector partitionFunction traceFolds
    spatial) boundaryGeometry.twistLaws.empty
    (imageUnit spatial partitionFunction traceFolds)

end Wormholes.TracePairingData.CBU
