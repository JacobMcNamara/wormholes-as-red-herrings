module

public import Wormholes.BUDualizable
public import Wormholes.BUFiniteResolution
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorGlue

/-!
# Testing tensor compatibility on images of minimal projectors

Tensoring the two finite resolutions of the identity shows that pairs of
sector inclusions jointly determine an arrow. For a natural family of
endomorphisms this reduces tensor compatibility to the atomic case.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Tensor products of finite sector inclusions are jointly epimorphic. -/
theorem SectorResolution.tensor_ext {X Y W : CBU.{w} bordisms partitionFunction traceFolds}
    (d : SectorResolution X) (e : SectorResolution Y)
    [Fintype d.occurrences] [Fintype e.occurrences]
    {f g : X ⊠ Y ⟶ W}
    (h : ∀ (i : d.occurrences) (j : e.occurrences),
      (i.val.inclusion ⊠ₘ j.val.inclusion) ≫ f = (i.val.inclusion ⊠ₘ j.val.inclusion) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← tensorMap_id,
    ← d.sum_id, ← e.sum_id, tensorMap_sum_left]
  simp only [tensorMap_sum_right, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tensorMap_comp, Category.assoc, Category.assoc, h i j]

/-- A natural family on the finite objects respects tensor products if it
does so for every pair of embedded simple objects. -/
theorem finite_tensor_end_of_sectors
    (m : ∀ {X : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders X → (X ⟶ X))
    (hm : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y) (f : X ⟶ Y), f ≫ m hy = m hx ≫ f)
    (h : ∀ (A B : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) (hb : B.IsMinimal),
      let a := (sector_of_minimal.{w} cylinders A ha).finiteDimensional cylinders
      let b := (sector_of_minimal.{w} cylinders B hb).finiteDimensional cylinders
      m (a.tensor symmetricLaws boundaryGeometry b) = (m a ⊠ₘ m b))
    {X Y : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
      (hy : IsFiniteDimensional cylinders Y) :
    m (hx.tensor symmetricLaws boundaryGeometry hy) = (m hx ⊠ₘ m hy) := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  let _ := (finiteDimensional_iff cylinders d).mp hx
  let _ := (finiteDimensional_iff cylinders e).mp hy
  let _ := Fintype.ofFinite d.occurrences
  let _ := Fintype.ofFinite e.occurrences
  refine d.tensor_ext symmetricLaws e fun i j => ?_
  have ha := (d.sector cylinders i).finiteDimensional cylinders
  have hb := (e.sector cylinders j).finiteDimensional cylinders
  have hab : m (ha.tensor symmetricLaws boundaryGeometry hb) = (m ha ⊠ₘ m hb) :=
    h i.val.obj j.val.obj i.val.minimal j.val.minimal
  rw [hm (ha.tensor symmetricLaws boundaryGeometry hb) (hx.tensor symmetricLaws boundaryGeometry hy)
    (i.val.inclusion ⊠ₘ j.val.inclusion), hab,
    ← tensorMap_comp, ← tensorMap_comp, hm ha hx i.val.inclusion, hm hb hy j.val.inclusion]

end Wormholes.TracePairingData.CBU
