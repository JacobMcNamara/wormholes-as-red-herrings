module

public import WStar.HilbertMatrixTest
public import Wormholes.BUPresentation
public import Wormholes.BUYonedaFunctor
public import Wormholes.BUYonedaCoefficients

/-!
# Separate normality of W*-categorical overlap

Pure tensor vectors are total in every overlap. Testing on these vectors
proves weak-star continuity in each variable with the actual preduals.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 60000

/-- Normality criterion for a completed orthogonal sum of tensor products. -/
theorem normal_of_pure {I : Type (max v r)} (E targetSpaces : I → Type (max v r w))
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]
    {U : Type (max v r w)} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (f : (X ⟶ X') → lp (fun i => HilbertTensor (E i) (targetSpaces i)) 2 →L[ℂ] U)
    (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ (c : ℂ) u, f (c • u) = c • f u)
    (hb : ∀ u, ‖f u‖ ≤ ‖u‖)
    (hc : ∀ i (y : E i) (x : targetSpaces i) (z : U),
      Continuous fun φ : WeakDual ℂ (Predual X X') =>
        inner ℂ z (f (fromWeak φ) (lp.single 2 i (HilbertTensor.pure y x)))) :
    (presentation.hom X X').Normal (WStar.Hilbert.duality
      (HilbertCat.of ℂ (lp (fun i => HilbertTensor (E i) (targetSpaces i)) 2))
      (HilbertCat.of ℂ U)) f := by
  refine WStar.Hilbert.normal_of_dense_family (presentation.hom X X') f ha hs hb
    (singlePureTensor E targetSpaces) (singlePureTensor_dense E targetSpaces) ?_
  rintro ⟨i,y,x⟩ z
  exact hc i y x z

theorem pre_normal (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (presentation.hom X X').Normal (WStar.Hilbert.duality
      (space sectors cylinders X' Y) (space sectors cylinders X Y)) (pre sectors cylinders Y) :=
  normal_of_pure (fun i => sectorHilbert sectors cylinders i Y) (fun i => incomingSectorHilbert sectors
    cylinders i X') (pre sectors cylinders Y)
    (pre_add sectors cylinders Y) (pre_smul sectors cylinders Y) (norm_pre_le sectors cylinders Y)
      (continuous_pre_coeff sectors cylinders)

theorem post_normal (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (presentation.hom Y Y').Normal (WStar.Hilbert.duality
      (space sectors cylinders X Y) (space sectors cylinders X Y')) (post sectors cylinders X) :=
  normal_of_pure (fun i => sectorHilbert sectors cylinders i Y) (fun i => incomingSectorHilbert sectors
    cylinders i X) (post sectors cylinders X)
    (post_add sectors cylinders X) (post_smul sectors cylinders X) (norm_post_le sectors cylinders X)
      (continuous_post_coeff sectors cylinders)

theorem against_normal (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    presentation.opposite.Normal WStar.Hilbert.presentation (against sectors cylinders Y) :=
  fun _ _ => pre_normal sectors cylinders Y

theorem test_normal (X : CBU.{w} bordisms partitionFunction traceFolds) :
    presentation.Normal WStar.Hilbert.presentation (test sectors cylinders X) :=
  fun _ _ => post_normal sectors cylinders X

end Overlap
end Wormholes.TracePairingData.CBU
