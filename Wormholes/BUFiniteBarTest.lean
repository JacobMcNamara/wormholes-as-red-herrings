module

public import Wormholes.BUFiniteBarTensor
public import Wormholes.BUBarTensorExt
public import Wormholes.BUBarTensorCorner

/-!
# Testing a natural tensor comparison on simple geometric images

It suffices to test the coevaluation identity on pairs of minimal projections.
Naturality transports this test to the two resolutions of the identity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 17500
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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint

open MonoidalCategory

section

variable {K : Type*} [Category* K] [MonoidalCategory K] {J : ObjectProperty K}
  [J.IsMonoidal] [RightRigidCategory J.FullSubcategory]
  {d : ∀ {A B : J.FullSubcategory}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)
  {A B D V : J.FullSubcategory}

private def IsNatural {A B C D M N : K} (e : A ⊗ B ≅ M) (e' : C ⊗ D ≅ N)
    (s : A ⟶ C) (r : B ⟶ D) (z : M ⟶ N) : Prop :=
  (s ⊗ₘ r) ≫ e'.hom = e.hom ≫ z

private theorem reverseNatural (f : A ⟶ B) (g : D ⟶ V)
    {r : (Aᘁ).obj ⟶ (Bᘁ).obj} {s : (Dᘁ).obj ⟶ (Vᘁ).obj}
    {z : ((A ⊗ D)ᘁ).obj ⟶ ((B ⊗ V)ᘁ).obj}
    (hr : (L.reversed.map f).unmop.hom = r)
    (hs : (L.reversed.map g).unmop.hom = s)
    (hz : (L.reversed.map (f ⊗ₘ g)).unmop.hom = z) :
    IsNatural (tensorComparison A D) (tensorComparison B V) s r z := by
  subst r s z
  let _ := L.reversedMonoidal
  exact congrArg (fun x => x.unmop.hom) (Functor.LaxMonoidal.μ_natural L.reversed f g)

end

private theorem natural_eq {M N : CBU.{w} bordisms partitionFunction traceFolds} (e : X ⊠ Y ≅ M)
    (e' : X' ⊠ Y' ≅ N)
    (s : X ⟶ X') (r : Y ⟶ Y') (z : M ⟶ N)
    (h : @IsNatural _ _ 𝕄 X Y X' Y' M N e e' s r z) :
    (s ⊠ₘ r) ≫ e'.hom = e.hom ≫ z := h

theorem finiteBarTensor_natural (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (hx' : IsFiniteDimensional cylinders X') (hy' : IsFiniteDimensional cylinders Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (conjugateMap g ⊠ₘ conjugateMap f) ≫ (finiteBarTensor symmetricLaws boundaryGeometry hx' hy').hom =
      (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom ≫ conjugateMap (f ⊠ₘ g) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let a : (⟨X, hx⟩ : CBUfd.{w} cylinders partitionFunction traceFolds) ⟶ ⟨X', hx'⟩ := ObjectProperty.homMk f
  let b : (⟨Y, hy⟩ : CBUfd.{w} cylinders partitionFunction traceFolds) ⟶ ⟨Y', hy'⟩ := ObjectProperty.homMk g
  refine natural_eq symmetricLaws boundaryGeometry _ _ _ _ _ ?_
  exact reverseNatural (finiteMonoidalDagger symmetricLaws boundaryGeometry) a b (r := conjugateMap f)
    (s := conjugateMap g) (z := conjugateMap (f ⊠ₘ g))
    (finiteReversedBar_map symmetricLaws boundaryGeometry a) (finiteReversedBar_map symmetricLaws
      boundaryGeometry b)
    (finiteReversedBar_map symmetricLaws boundaryGeometry (a ⊗ₘ b))

private theorem compare_of_sectors
    (m : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders X →
      IsFiniteDimensional cylinders Y →
      (conjugateObj Y ⊠ conjugateObj X ⟶ conjugateObj (X ⊠ Y)))
    (hm : ∀ {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y) (hx' : IsFiniteDimensional cylinders X')
        (hy' : IsFiniteDimensional cylinders Y')
      (f : X ⟶ X') (g : Y ⟶ Y'), (conjugateMap g ⊠ₘ conjugateMap f) ≫ m hx' hy' = m hx hy ≫
        conjugateMap (f ⊠ₘ g))
    (v : ∀ X Y : CBU.{w} bordisms partitionFunction traceFolds, conjugateObj Y ⊠ conjugateObj X ⟶
      conjugateObj (X ⊠ Y))
    (hv : ∀ {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ X') (g : Y ⟶ Y'),
      (conjugateMap g ⊠ₘ conjugateMap f) ≫ v X' Y' = v X Y ≫ conjugateMap (f ⊠ₘ g))
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (h : ∀ (A B : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) (hb : B.IsMinimal),
      m ((sector_of_minimal cylinders A ha).finiteDimensional cylinders)
        ((sector_of_minimal cylinders B hb).finiteDimensional cylinders) =
          v (ofProjector A) (ofProjector B)) :
    m hx hy = v X Y := by
  let d := Classical.choice (atomic cylinders X)
  let e := Classical.choice (atomic cylinders Y)
  let _ := finiteOccurrences hx
  let _ := finiteOccurrences hy
  refine SectorResolution.bar_tensor_ext symmetricLaws boundaryGeometry.unitorLaws e d ?_
  intro j i
  have hi := (sector_of_minimal.{w} cylinders i.val.obj i.val.minimal).finiteDimensional cylinders
  have hj := (sector_of_minimal.{w} cylinders j.val.obj j.val.minimal).finiteDimensional cylinders
  exact (hm hi hj hx hy i.val.inclusion j.val.inclusion).trans
    ((congrArg (fun f => f ≫ conjugateMap (i.val.inclusion ⊠ₘ j.val.inclusion))
      (h i.val.obj j.val.obj i.val.minimal j.val.minimal)).trans (hv i.val.inclusion j.val.inclusion).symm)

variable (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A))
  (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local notation "Φ" => barTensorRevIso symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry ν hν

theorem finiteBarTensor_of_sectors (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (h : ∀ (A B : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) (hb : B.IsMinimal),
      (finiteBarTensor.{w} symmetricLaws boundaryGeometry ((sector_of_minimal cylinders A ha).finiteDimensional
        cylinders)
        ((sector_of_minimal cylinders B hb).finiteDimensional cylinders)).hom =
          (Φ (ofProjector.{w} A) (ofProjector.{w} B)).hom) :
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom = (Φ X Y).hom :=
  compare_of_sectors symmetricLaws boundaryGeometry (fun hx hy =>
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom)
    (fun a b c d f g => finiteBarTensor_natural symmetricLaws boundaryGeometry a b c d f g) (fun A B =>
      (Φ A B).hom)
    (fun f g => barTensorRevIso_natural symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry ν hν f
      g) hx hy h

end Wormholes.TracePairingData.CBU
