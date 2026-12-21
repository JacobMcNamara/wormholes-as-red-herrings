module

public import Wormholes.BUFiberRestriction
public import Wormholes.BUExtendedAntiunitaryTest
public import Wormholes.BURegularAction
public import Wormholes.BUQFTHilbertExtension

/-!
# Restriction intertwines the entire regular double commutant
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData.CBU.FiberRestriction

open scoped CBU CBUvN

universe w h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {tensorators :
    symmetricLaws.TensoratorMatrices sectors}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction} (e : FiberRestriction.{w} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (L : ∀ A B, 𝒵.evolution.HomKetData A B) {A B : Obj}

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵ᵛᴺ" => EuclideanEvolution.qftOnVn traceFolds L
attribute [local irreducible] embedding extendedMap regularAction

theorem regular (u : bordisms.HSHom partitionFunction A B) (x : extendedSpace.{w} sectors cylinders ι[A]) :
    e.val B (regularAction sectors cylinders (B := B) x u) =
      (L A B).action u (e.val A x) := by
  induction u using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero, zero_apply]
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    change e.val B (regularAction sectors cylinders (B := B) x (bordisms.ket partitionFunction f)) =
      (L A B).action (bordisms.ket partitionFunction f) (e.val A x)
    rw [regularAction_apply, EuclideanEvolution.HomKetData.action_ket]
    exact e.bordism f x

theorem double (f : d[A] ⟶ d[B]) (x : extendedSpace.{w} sectors cylinders ι[A]) :
    e.val B (𝒵map (embedding.map f) x) = (𝒵ᵛᴺ).map f (e.val A x) := by
  have hlim := extendedCylinder_strong sectors (cylinders := cylinders) A x
  have l := ((e.val B).continuous.comp (𝒵map (embedding.map f)).continuous).continuousAt.tendsto.comp hlim
  have r := (((𝒵ᵛᴺ).map f).continuous.comp (e.val A).continuous).continuousAt.tendsto.comp hlim
  refine tendsto_nhds_unique_of_eventuallyEq l r (Filter.Eventually.of_forall fun t => ?_)
  let u := bordisms.ket partitionFunction (cylinders.cyl A t)
  change e.val B (𝒵map (embedding.map f) (𝒵map (embedding.map (X := d[A]) (Y := d[A])
    (vNOfHS partitionFunction traceFolds u)) x)) =
    EuclideanEvolution.lift L f.property (e.val A (𝒵map (embedding.map (X := d[A]) (Y := d[A])
    (vNOfHS partitionFunction traceFolds u)) x))
  have h := e.regular L u x
  rw [regularAction_apply] at h
  erw [h, EuclideanEvolution.lift_action L f.property u, ← extendedDouble_comp, regularAfter]
  simpa only [regularAction_apply] using e.regular L (f.val A u) x

end Wormholes.TracePairingData.CBU.FiberRestriction
