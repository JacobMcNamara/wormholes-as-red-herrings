module

public import Wormholes.BUSingleBlock
public import Wormholes.BUBlockTopology
public import Wormholes.BUOrthogonal

/-!
# Central projections for the simple sectors

The identity on one multiplicity space and zero on all other spaces define
a natural projection on each object.  These projections are pairwise
orthogonal. Their strong sum fixes every multiplicity space, hence is the
identity. The same sum converges in the weak-star topology.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- The central projection onto the full multiplicity of the given sector. -/
def centralBlock (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶ X :=
  singleBlock sectors cylinders i (ContinuousLinearMap.id ℂ (sectorHilbert sectors cylinders i X))

@[simp] theorem sectorMap_centralBlock (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    sectorMap sectors cylinders i (centralBlock sectors cylinders i X) = ContinuousLinearMap.id ℂ _ :=
  sectorMap_singleBlock sectors cylinders i _

theorem sectorMap_centralBlock_ne (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds)
    {j : sectors.Index}
    (h : j ≠ i) : sectorMap sectors cylinders j (centralBlock sectors cylinders i X) = 0 :=
  sectorMap_singleBlock_ne sectors cylinders i _ h

/-- Every arrow commutes with the two sector projections at its endpoints. -/
theorem centralBlock_natural (i : sectors.Index) (f : X ⟶ Y) :
    centralBlock sectors cylinders i X ≫ f = f ≫ centralBlock sectors cylinders i Y := by
  apply sectorMap_ext sectors cylinders
  intro j
  rw [sectorMap_comp, sectorMap_comp]
  by_cases h : j = i
  · subst j
    rw [sectorMap_centralBlock, sectorMap_centralBlock,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  · rw [sectorMap_centralBlock_ne sectors cylinders i X h, sectorMap_centralBlock_ne sectors cylinders i Y h,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

set_option maxHeartbeats 700000 in
/-- The sector projections as an endomorphism of the identity functor. -/
def centralNatTrans (i : sectors.Index) : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ⟶
    𝟭 (CBU.{w} bordisms partitionFunction traceFolds) where
  app X := centralBlock sectors cylinders i X
  naturality X Y f := by
    change f ≫ centralBlock sectors cylinders i Y = centralBlock sectors cylinders i X ≫ f
    exact (centralBlock_natural sectors cylinders i f).symm

@[simp] theorem centralBlock_dagger (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    dagger (centralBlock sectors cylinders i X) = centralBlock sectors cylinders i X := by
  unfold centralBlock
  rw [singleBlock_dagger, ContinuousLinearMap.adjoint_id]

@[simp] theorem centralBlock_idempotent (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    centralBlock sectors cylinders i X ≫ centralBlock sectors cylinders i X =
      centralBlock sectors cylinders i X := by
  apply sectorMap_ext sectors cylinders
  intro j
  rw [sectorMap_comp]
  by_cases h : j = i
  · subst j
    rw [sectorMap_centralBlock, ContinuousLinearMap.id_comp]
  · rw [sectorMap_centralBlock_ne sectors cylinders i X h, ContinuousLinearMap.zero_comp]

theorem centralBlock_orthogonal (X : CBU.{w} bordisms partitionFunction traceFolds) {i j : sectors.Index}
    (h : i ≠ j) :
    centralBlock sectors cylinders i X ≫ centralBlock sectors cylinders j X = 0 := by
  apply sectorMap_ext sectors cylinders
  intro k
  have hz : sectorMap sectors cylinders k (0 : X ⟶ X) = 0 :=
    (sectorFunctor (sector_simple.{w} sectors cylinders k)).map_zero X X
  rw [sectorMap_comp, hz]
  by_cases hk : k = i
  · subst k
    rw [sectorMap_centralBlock_ne sectors cylinders j X h, ContinuousLinearMap.zero_comp]
  · rw [sectorMap_centralBlock_ne sectors cylinders i X hk, ContinuousLinearMap.comp_zero]

theorem centralBlock_sums (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (∀ A x, HasSum (fun i => (centralBlock sectors cylinders i X).val.val A x) (X.projector.val A x)) ∧
    HasSum (fun i => weak (centralBlock sectors cylinders i X)) (weak (𝟙 X)) := by
  obtain ⟨q, _, _, hq, hs, hw⟩ := orthogonal_sum (fun i => centralBlock sectors cylinders i X)
    (fun i => centralBlock_idempotent sectors cylinders i X) (fun i => centralBlock_dagger sectors cylinders i X)
    (fun _ _ h => centralBlock_orthogonal sectors cylinders X h)
  have he : q = 𝟙 X := by
    apply sectorMap_ext sectors cylinders
    intro i
    have hi := congrArg (sectorMap sectors cylinders i) (hq i)
    rw [sectorMap_comp, sectorMap_centralBlock, ContinuousLinearMap.comp_id] at hi
    rw [sectorMap_id]
    exact hi
  subst q
  exact ⟨hs, hw⟩

/-- The partial sums converge strongly to the identity on every regular space
restricted to the supporting projection. -/
theorem centralBlock_strong_sum (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj)
    (x : X.ambient.overlapSpace A) :
    HasSum (fun i => (centralBlock sectors cylinders i X).val.val A x) (X.projector.val A x) :=
  (centralBlock_sums sectors cylinders X).1 A x

/-- The central projections resolve the identity in the weak-star topology. -/
theorem centralBlock_weak_sum (X : CBU.{w} bordisms partitionFunction traceFolds) :
    HasSum (fun i => weak (centralBlock sectors cylinders i X)) (weak (𝟙 X)) :=
  (centralBlock_sums sectors cylinders X).2

end Wormholes.TracePairingData.CBU
