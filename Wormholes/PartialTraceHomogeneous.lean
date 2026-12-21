module

public import Wormholes.PartialTraceSimple
public import Wormholes.ParityProduct

/-!
# Partial trace of the symmetry for a homogeneous object (§9.2)

Suppose θ_V acts as a scalar a, with a² = 1, on the image of
a Hilbert–Schmidt projector. Exchange two copies of V and take
the partial trace over one of them. The result is a times the
identity. By monoidality of the twist, the scalar on the n-th
tensor power of a simple object μ is the n-th power of θ_μ.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

open CategoryTheory

/-- The action of the twist by postcomposition multiplies the
Hilbert–Schmidt projector representing V by a scalar a with a² = 1.
The projector need not be minimal. -/
structure TwistEigen {V : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector)
    (a : ℂ) : Prop where
  square : a ^ 2 = 1
  eigen : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction V.obj (boundaryOps.twist V.obj) v.ket =
    a • v.ket

/-- The partial trace of the symmetry on V ⊔ V, tensored with 1_Y, is a · 1_{V ⊔ Y}. -/
theorem partialTraceOfSymmetry_of_twistEigen {V : ProjectorImage bordisms partitionFunction traceFolds}
    (v : V.HSProjector) (a : ℂ)
    (ha : a ^ 2 = 1)
    (he : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction V.obj (boundaryOps.twist V.obj) v.ket =
      a • v.ket) :
    symmetricLaws.PartialTraceOfSymmetry v a := by
  intro Y y
  have h := symmetricLaws.leftTrace_headSwap y v a he
  rw [symmetricLaws.headSwap_unitary, ← symmetricLaws.leftTrace_dagger, h,
    imageDagger_smul, imageDagger_id]
  rcases sq_eq_one_iff.mp ha with h' | h' <;> simp [h']

namespace TwistEigen

variable {symmetricLaws} {V X : ProjectorImage bordisms partitionFunction traceFolds} {v : V.HSProjector}
  {x : X.HSProjector} {a b : ℂ}

theorem partialTraceOfSymmetry (h : symmetricLaws.TwistEigen v a) : symmetricLaws.PartialTraceOfSymmetry v a :=
  symmetricLaws.partialTraceOfSymmetry_of_twistEigen v a h.square h.eigen

/-- The monoidal twist law multiplies the signs of tensor factors. -/
theorem prod (hv : symmetricLaws.TwistEigen v a) (hx : symmetricLaws.TwistEigen x b) (twistLaws :
    boundaryOps.TwistLaws) :
    symmetricLaws.TwistEigen (symmetricLaws.prodHSProjector v x) (a * b) := by
  refine ⟨?_, ?_⟩
  · rw [mul_pow, hv.square, hx.square, one_mul]
  · exact symmetricLaws.ketBoundaryIsos.twist_tensor partitionFunction (twistLaws.pair _ _)
      (symmetricLaws.posts.pair _ _)
      v.ket x.ket hv.eigen hx.eigen

end TwistEigen

/-- Every simple representative has its intrinsic twist sign. -/
theorem sectorTwistEigen (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) :
    symmetricLaws.TwistEigen ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
      (symmetricLaws.sign twistLaws sectors i) := by
  refine ⟨symmetricLaws.sign_sq twistLaws sectors i, ?_⟩
  exact symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.swaps.invol twistLaws.natural
    (sectors.rep i) (sectors.minimal i) _ ((sectors.rep i).hsProjector cylinders (sectors.minimal i)).eq

/-- The empty representative has twist sign one. -/
theorem emptyTwistEigen (twistLaws : boundaryOps.TwistLaws) :
    symmetricLaws.TwistEigen (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) 1 := by
  refine ⟨by simp, ?_⟩
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.twist
    spatial.empty) (spatial.emptyKet partitionFunction) =
    (1 : ℂ) • spatial.emptyKet partitionFunction
  rw [twistLaws.empty, symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _
    symmetricLaws.posts.ident, one_smul]

/-- Tensor powers, including the empty zeroth power, inherit the power of
the intrinsic twist sign. -/
theorem powerTwistEigen (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (twistLaws :
    boundaryOps.TwistLaws)
    (i : sectors.Index) (n : ℕ) :
    symmetricLaws.TwistEigen (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.sign twistLaws sectors i ^ n) := by
  induction n with
  | zero => exact symmetricLaws.emptyTwistEigen twistLaws
  | succ n ih =>
    have h := (symmetricLaws.sectorTwistEigen sectors twistLaws i).prod ih twistLaws
    refine ⟨?_, ?_⟩
    · simpa only [pow_succ'] using h.square
    · rw [pow_succ']
      exact h.eigen

/-- The partial trace formula for a tensor power of a simple object, including n = 0. -/
theorem powerPartialTraceOfSymmetry (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (twistLaws : boundaryOps.TwistLaws)
    (i : sectors.Index) (n : ℕ) :
    symmetricLaws.PartialTraceOfSymmetry (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.sign twistLaws sectors i ^ n) :=
  (symmetricLaws.powerTwistEigen sectors twistLaws i n).partialTraceOfSymmetry

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
