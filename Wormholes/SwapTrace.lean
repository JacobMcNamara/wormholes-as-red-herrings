module

public import Wormholes.FusionParity
public import Wormholes.SwapClosure

/-!
# The completed trace of exchange

The geometric swap Gram identity extends to four completed Hilbert arrows.
On the tensor square of a simple object μ, its value is
the intrinsic twist sign times the intrinsic dimension.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

namespace KetBoundaryIsos

variable (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds)

/-- The swap contraction without a spectator boundary, extended from
bordisms to the Hilbert spaces of morphisms. -/
theorem pair_swap_inner (h : boundaryOps.SwapCoherence) (gluing : boundaryOps.Gluing)
    (ht : boundaryOps.TraceSwap)
    {A X : Obj} (f g : bordisms.HSHom partitionFunction A A) (x y : bordisms.HSHom partitionFunction X A) :
    inner ℂ (disjointUnion.tensor partitionFunction A A X A f x)
      (ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj A X) (boundaryOps.swap A A)
        (disjointUnion.tensor partitionFunction A A X A g y)) =
      inner ℂ x (compose partitionFunction traceFolds X A A
        (compose partitionFunction traceFolds A A A (ketBoundaryIsos.postUnitary partitionFunction A
          (boundaryOps.twist A) g) (bordisms.dagger partitionFunction f)) y) := by
  induction f using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd f₁ f₂ h₁ h₂ =>
    simp only [map_add, add_apply, inner_add_left, inner_add_right, h₁, h₂]
  | hsmul c f hf =>
    simp only [map_smul, smul_apply, map_smulₛₗ, inner_smul_left, inner_smul_right, hf]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction A A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd g₁ g₂ h₁ h₂ => simp only [map_add, add_apply, inner_add_right, h₁, h₂]
    | hsmul c g hg => simp only [map_smul, smul_apply, inner_smul_right, hg]
    | hket g =>
      induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
      | hsmul c x hx => simp only [map_smul, inner_smul_left, hx]
      | hket x =>
        induction y using (bordisms.homKernel partitionFunction X A).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
        | hsmul c y hy => simp only [map_smul, inner_smul_right, hy]
        | hket y =>
          rw [disjointUnion.tensor_ket, disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket,
            ketBoundaryIsos.postUnitary_ket,
            bordisms.dagger_ket, compose_ket, compose_ket, bordisms.overlap, bordisms.overlap]
          exact congrArg partitionFunction.ζ (h.pair_swap_gram gluing ht f g x y)

end KetBoundaryIsos

namespace SymmetricLaws

variable (symmetricLaws : boundaryOps.SymmetricLaws) (twistLaws : boundaryOps.TwistLaws) (sectors :
  SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The trace of the symmetry exchanging the two copies of μ in μ ⊔ μ
is the fermion parity of μ times d_μ. -/
theorem swap_trace (i : sectors.Index) (a : bordisms.HSHom partitionFunction (sectors.rep i).obj
    (sectors.rep i).obj)
    (ha : regularL partitionFunction traceFolds a = (sectors.rep i).projector) :
    inner ℂ
      (disjointUnion.tensor partitionFunction (sectors.rep i).obj (sectors.rep i).obj (sectors.rep i).obj
        (sectors.rep i).obj a a)
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj (sectors.rep i).obj
        (sectors.rep i).obj)
        (boundaryOps.swap (sectors.rep i).obj (sectors.rep i).obj)
        (disjointUnion.tensor partitionFunction (sectors.rep i).obj (sectors.rep i).obj (sectors.rep i).obj
          (sectors.rep i).obj a a)) =
      symmetricLaws.sign twistLaws sectors i * (sectors.sectorDimension cylinders i : ℂ) := by
  have hfixed : (sectors.rep i).projector (sectors.rep i).obj a = a :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds (sectors.minimal i).1 (sectors.minimal i).1.under_self
        (sectors.minimal i).1 ha).trans ha.symm)
  have haa : compose partitionFunction traceFolds (sectors.rep i).obj (sectors.rep i).obj (sectors.rep i).obj
    a a = a := by
    change regularL partitionFunction traceFolds a (sectors.rep i).obj a = a
    rw [ha, hfixed]
  have hd : regularL partitionFunction traceFolds (bordisms.dagger partitionFunction a) =
    (sectors.rep i).projector := by
    funext X
    change compose partitionFunction traceFolds X (sectors.rep i).obj (sectors.rep i).obj (bordisms.dagger
      partitionFunction a) = _
    rw [← compose_adjoint]
    change (regularL partitionFunction traceFolds a X).adjoint = _
    rw [ha, (sectors.minimal i).1.self]
  have hdag : bordisms.dagger partitionFunction a = a := regularL_injective partitionFunction traceFolds
    cylinders (hd.trans ha.symm)
  have htwist : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep i).obj
    (boundaryOps.twist (sectors.rep i).obj) a =
      symmetricLaws.sign twistLaws sectors i • a :=
    symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      (sectors.rep i) (sectors.minimal i) a ha
  have hw : sectors.sectorDimension cylinders i = ‖a‖ ^ 2 :=
    (sectors.rep i).dimension_eq cylinders (sectors.minimal i) a ha
  rw [symmetricLaws.ketBoundaryIsos.pair_swap_inner partitionFunction traceFolds symmetricLaws.swaps
    symmetricLaws.glue symmetricLaws.trace,
    htwist, hdag, map_smul, smul_apply, haa, map_smul, smul_apply, haa,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
  norm_cast

end SymmetricLaws
end Wormholes.TracePairingData.BoundaryOps
